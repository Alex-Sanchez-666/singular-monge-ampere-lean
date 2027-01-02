"""Compare the arXiv source and Lean entry points with the checked-in index."""
from pathlib import Path
from hashlib import sha256
import argparse
import re
from audit import inventory, require

ENTRIES = """th:local local_regularity
th:liouville liouville realize_radial realize_fast_density growth_in_dimension_three
th:unique median_scale_local_density median_scale_convex_support full_support_homeomorphism
th:range distribution_range low_dimension_full_range realize_normal_dimension
lem:regions unitBall_regions unitBall_regions_inter gradient_region_inverse gradient_region_law median_null
lem:exposed one_sided_localization
lem:normal-mass john_mass_and_width
lem:compression section_blowup compression
lem:long long_axis_count
th:dimension contact_dimension
lem:views affine_views ProjectedViewLaw.principal
pr:height-limit original_functional_limit limit_functional_bounds limit_functional_ac height_dissipation_ae height_limit
lem:cutoff cutoff_lemma
pr:project physical_limit projected_equation
lem:plateau plateau_lemma
lem:bl vector_variance_lemma
lem:ball ball_lemma
lem:propagation propagation_in_height
lem:replacement replacement_supremum
lem:modes modes_global modes_lemma
cor:preliminary preliminary_rigidity exact_critical_rigidity
lem:reflection cone_reflection
lem:least least_dimension
pr:split axis_splitting
lem:short-plane short_plane
cor:cylinder cylinder_of_liouville
pr:fast realize_fast
pr:ray ray_realization rayDomain_frontier
lem:contact contact_rigidity
cor:contours quantile_contour_properties boundary_contours
cor:inverse inverse_slope_scale inverse_rank_scale
pr:flat support_flatness flat_optimal no_stronger_flatness quadratic_separation_interior
th:tangent median_tangent median_tangent_relative
th:contrast median_contrast
cor:oscillation median_oscillation
th:cone-shape cone_shape
th:planar plane_log_asymptotic
lem:plane-green plane_green
cor:planar-transverse plane_transverse_corollary""".splitlines()
TOPICS = """Local regularity
Growth and rigidity
The median and its scale
Range of the distribution function
Central regions and their laws
Localization from one side
Mass and width in John coordinates
Blow-up and compression of sections
Counting long axes
Dimension of the contact set
Affine views of a solution
Monotonicity in the limit
Cutoff estimates
The projected equation
Plateaus of the height functional
Vector variance
The ball estimate
Propagation in height
Replacement by a supremum
Spherical modes
Preliminary rigidity
Reflection of cones
The least dimension
Splitting the axes
The short plane
Two scales at infinity
Realizing fast growth
A bounded example with a missing ray
Rigidity of the contact set
Two families of contours
The inverse scale
Flatness of the support
The tangent at the median
Small density contrast
Vanishing lower mean oscillation
Shape of the cone
Planar logarithmic asymptotics
The planar Green identity
Transverse growth in the plane""".splitlines()
GROUPS = {"th:local": "Main theorems", "lem:regions": "Local geometry",
          "lem:views": "Limits and projection", "lem:replacement": "Rigidity and growth",
          "pr:ray": "Transport and the median", "th:cone-shape": "Cones and the plane"}
EXTRAS = ["normalized_cut_mass", "cut_density_mass", "exposed_cut_growth",
          "exterior_hessian", "ray_continuation"]
REPORT = Path("CORRESPONDENCE.md")
BEGIN = re.compile(r"^\\begin\{(theorem|lemma|proposition|corollary)\}", re.M)


def extract(sections):
    found = {}
    for path in sorted(sections.glob("*.tex")):
        source = path.read_text(encoding="utf8")
        for m in BEGIN.finditer(source):
            kind = m[1]
            end = "\\end{" + kind + "}"
            block = source[m.start():source.index(end, m.end()) + len(end)]
            label = re.search(r"\\label\{([^}]+)\}", block)[1]
            require(label not in found, f"duplicate label {label}")
            line = source.count("\n", 0, m.start()) + 1
            found[label] = (f"{path.name} {line}", kind, sha256(block.encode()).hexdigest())
    return found


def render(paper):
    paths = [Path("P21481.lean"), *sorted(Path("P21481").rglob("*.lean"))]
    _, decl = inventory(paths)
    manifest = "".join(f"{sha256(path.read_bytes()).hexdigest()}  {path}\n" for path in paths)
    sections = paper / "sections"
    files = sorted(sections.glob("*.tex"))
    includes = re.findall(r"\\input\{sections/([^}]+)\}", (paper / "main.tex").read_text())
    require(sorted(includes) == sorted(p.stem for p in files), "missing or extra section")
    other = [(p.name, i, line) for p in files for i, line in enumerate(p.read_text().splitlines(), 1)
             if re.search(r"\\begin\{(?:example|remark)\}", line)]
    require(len(other) == 1 and other[0][:2] == ("range.tex", 149)
            and r"\label{rem:extension}" in other[0][2], "review additional numbered environments")
    found = extract(sections)
    rows = [line for line in Path("Claims.md").read_text().splitlines()
            if re.match(r"^\| [^ |]+\.tex \d+ \|", line)]
    require(len(rows) == len(found) == len(ENTRIES) == len(TOPICS) == 39, "statement count changed")
    types = Path("verification/phase1-types.txt")
    lines = [(m[1], i) for i, line in enumerate(types.read_text().splitlines(), 1)
             if (m := re.match(r"^@?P21481\.([\w.]+)", line))]
    require([name for name, _ in lines] == [n for r in ENTRIES for n in r.split()[1:]] + EXTRAS,
            "unexpected Lean type report")
    starts = dict(lines)
    out = ["# From the paper to Lean", "",
           "[arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Overview](README.md) · [Assumptions](GUIDE.md#what-is-assumed) · [Detailed notes](Claims.md)", "",
           " · ".join(f"[{g}](#{g.lower().replace(' ', '-')})" for g in GROUPS.values()), "",
           "Each row gives a topic, its manuscript label and the source line. Follow **proof** to the declaration or **type** to its full Lean signature. Multiple entries in a row cover different parts of one result.",
           "", "[Continuation remark and thin cylinders](#beyond-the-39-results) · [How to verify this index](#reproducing-the-index)"]
    def pair(name):
        path, line = decl["P21481." + name]
        return f"[proof]({path}#L{line}) · [type]({types}#L{starts[name]})"
    hashes = [f"{sha256(manifest.encode()).hexdigest()}  Lean source manifest ({len(paths)} files)"]
    for row, entry, topic in zip(rows, ENTRIES, TOPICS):
        _, loc, kind, label, prefix, *_ = map(str.strip, row.split("|"))
        key, *names = entry.split()
        require(label == key and label in found and names, entry)
        place, env, digest = found.pop(label)
        require((place, env, digest[:16]) == (loc, kind, prefix), label)
        if key in GROUPS:
            out += ["", "## " + GROUPS[key], "",
                    "| Result | Source | Lean |", "|---|---|---|"]
        links = []
        hashes.append(f"{digest}  {label}")
        for name in names:
            path, line = decl["P21481." + name]
            links.append(f"`{name}` · {pair(name)}")
            hashes.append(f"{sha256(path.read_bytes()).hexdigest()}  {path}:{line}")
        out.append(f"| **{topic}**<br>`{label}` | {loc} | {'<br>'.join(links)} |")
    require(not found, "unlisted statements")
    hashes.extend(f"{sha256(p.read_bytes()).hexdigest()}  sections/{p.name}" for p in files)
    out += ["", "## Beyond the 39 results", "",
            "The [continuation remark](REVIEW.md#continuation-of-the-potential) appears in `range.tex` at line 149 (`rem:extension`).", "",
            *[f"- `{name}` · {pair(name)}" for name in EXTRAS], "",
            "The [thin-cylinder example](REVIEW.md#why-does-doubling-fail) in `scale.tex` is proved in [ThinExample](P21481/ThinExample.lean#L12).", "",
            "## Reproducing the index", "",
            "From the project root run `python3 scripts/correspondence.py /path/to/unpacked-paper` "
            "with the source tree containing `main.tex` and `sections/`. "
            "Run `python3 scripts/test_correspondence.py /path/to/unpacked-paper` to test rejection of changed sources. The index checks locations and hashes across the entire Lean project. It cannot decide whether two statements have the same mathematical meaning.", "",
            "<details><summary>SHA-256 of the main file, statement blocks and linked Lean files</summary>", "",
            "```text", sha256((paper / "main.tex").read_bytes()).hexdigest() + "  main.tex",
            *hashes, "```", "", "</details>", ""]
    return "\n".join(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", type=Path)
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    result = render(args.paper)
    if args.generate:
        with REPORT.open("x", encoding="utf8") as stream:
            stream.write(result)
    require(REPORT.read_text(encoding="utf8") == result, "index mismatch")
    print("39 results matched, one additional numbered remark located")
