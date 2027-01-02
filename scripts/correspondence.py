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


def paper_numbers(paper):
    """Follow the shared theorem counter and appendix reset in this manuscript."""
    main = (paper / "main.tex").read_text()
    require(r"\newtheorem{theorem}{Theorem}[section]" in main, "review numbering")
    numbers = {}
    for appendix, part in enumerate(main.split(r"\appendix")):
        section = index = 0
        for stem in re.findall(r"\\input\{sections/([^}]+)\}", part):
            path = paper / "sections" / (stem + ".tex")
            for line_no, line in enumerate(path.read_text().splitlines(), 1):
                if line.startswith(r"\section{"):
                    section += 1
                    index = 0
                if BEGIN.match(line) or line.startswith(r"\begin{remark}"):
                    index += 1
                    prefix = chr(64 + section) if appendix else str(section)
                    numbers[f"{path.name} {line_no}"] = f"{prefix}.{index}"
    require(len(numbers) == 40, "review numbered statements")
    return numbers


def law_versions(decl, report):
    """Compare each density application with its last checked transport version."""
    types = {m[1]: i for i, line in enumerate(report, 1)
             if (m := re.match(r"^@?P21481\.([\w.]+)", line))}
    result = {"gradient_region_inverse": "rankPotential_region_inverse",
              "gradient_region_law": "rankPotential_region_law",
              "median_null": "rankPotential_median_null"}

    def signature(n):
        path, row = decl["P21481." + n]
        s = "\n".join(path.read_text().splitlines()[row-1:])
        return s.split(":= by", 1)[0].removeprefix("theorem " + n)

    for n in types:
        if not n.endswith("_from_law"):
            continue
        base = n.removesuffix("_from_law")
        prev = next(base+s for s in ("_spherical", "_proved", "") if base+s in types)
        if base.endswith("_variance"):
            prev = base
            base = base.removesuffix("_variance")
        if base.endswith("_dirichlet"):
            prev = base
            base = base.removesuffix("_dirichlet")
        if base.endswith("_schauder"):
            prev = base
            base = base.removesuffix("_schauder")
        if base.endswith("_linear"):
            prev = base
            base = base.removesuffix("_linear")
        old = signature(prev)
        if base == "median_contrast":
            old = old.replace("∀ (u p : E → ℝ) (X : Set E),\n      ConvexOn ℝ (ball (0:E) 1) u →",
                              "∀ (P : Measure E) [IsProbabilityMeasure P] (p : E → ℝ) (X : Set E),")
        else:
            old = old.replace("{u p : E → ℝ}", "{p : E → ℝ}").replace(
                "(hc : ConvexOn ℝ (ball (0:E) 1) u)", "(P : Measure E) [IsProbabilityMeasure P]")
        old = old.replace("(rankLaw μ).map (gradient u)", "P")
        expected = re.sub(r"\bu\b", "(rankPotential μ P)", old)
        require(expected.split() == signature(n).split(), "changed law application " + n)
        def priority(key):
            for i, suffix in enumerate(("_linear", "_schauder", "_dirichlet", "_variance")):
                if key.endswith(suffix + "_from_law"):
                    return i
            return 4
        if base not in result or priority(n) < priority(result[base]):
            result[base] = n
    for suffix in ("_variance", "_dirichlet", "_schauder", "_linear"):
        require(sum(n.endswith(suffix + "_from_law") for n in types) == 4,
                "missing earlier law versions")
    require(sum(n.endswith("_linear_from_law") for n in result.values()) == 4,
            "missing Schauder law versions")
    inventory_rows = Path("PHASE2.md").read_text().splitlines()
    expected_names = {line.split("]")[0][3:] for line in inventory_rows
                      if line.startswith("| [") and "verification/phase1-types.txt" in line
                      and "TransportData" in line}
    require(len(result) == 18 and set(result) == expected_names and
            all(n in types for n in result.values()), "incomplete transport applications")
    return {base: (n, types[n]) for base, n in result.items()}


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
    numbers = paper_numbers(paper)
    newer = Path("verification/phase2-types.txt")
    new_lines = newer.read_text().splitlines()
    require(newer.read_text().startswith(types.read_text()), "changed baseline signatures")
    updated = {}
    for i, line in enumerate(new_lines, 1):
        m = re.match(r"^@P21481\.([\w.]+)_(proved|intrinsic|expanded|brunn|spherical|variance|dirichlet|schauder|linear)\b", line)
        if m and m[1] in dict(lines):
            updated[m[1]] = (m[1] + "_" + m[2], i)
    require(len(updated) == 33, "missing strengthened signature")
    for name in updated:
        for suffix in ("_linear", "_schauder", "_dirichlet", "_variance", "_spherical", "_brunn", "_expanded", "_intrinsic", "_proved"):
            if "P21481." + name + suffix in decl:
                require(updated[name][0] == name + suffix, "missing latest reduction")
                break
    require(sum(n.endswith("_linear") for n, _ in updated.values()) == 12,
            "missing Schauder applications")
    for suffix, count in (("_expanded", 18), ("_brunn", 17), ("_spherical", 13), ("_variance", 19), ("_dirichlet", 14), ("_schauder", 11)):
        require(sum(any(line.startswith("@P21481." + name + suffix + " ") for line in new_lines)
                    for name in updated) == count,
                "missing earlier applications")
    # Fully explicit declarations such as bm_combine print without a leading @.
    names = [m[1] for line in new_lines if (m := re.match(r"^@?P21481\.([\w.]+)", line))]
    require(len(names) == len(set(names)) == 699 and all("P21481." + n in decl for n in names),
            "incomplete phase 2 signature report")
    laws = law_versions(decl, new_lines)
    starts = dict(lines)
    out = ["# From the paper to Lean", "",
           "[arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Overview](README.md) · [Assumptions](GUIDE.md#what-is-assumed) · [Detailed notes](Claims.md)", "",
           " · ".join(f"[{g}](#{g.lower().replace(' ', '-')})" for g in GROUPS.values()), "",
           "Numbers follow the shared theorem counter in the arXiv source. **From the law** constructs the transport from the probability measure. **Stronger proof** links to a [phase 2 reduction](PHASE2.md). Follow **proof** to the declaration or **type** to its full Lean signature. Multiple entries in a row cover different parts of one result.",
           "", "[Continuation remark and thin cylinders](#beyond-the-39-results) · [How to verify this index](#reproducing-the-index)"]
    def pair(name):
        path, line = decl["P21481." + name]
        old = f"[proof]({path}#L{line}) · [type]({types}#L{starts[name]})"
        if name == "plane_green":
            key = "P21481.strict_local_section"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += (f"<br>[Local section]({path}#L{line}) · [type]({newer}#L{idx})"
                    " · [open estimate](PHASE2.md#nonlinear-interior-regularity)")
            key = "P21481.section_uniform_bounds"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Depth and slopes]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_compactness"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Compactness]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_compactness_mass"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Limit mass bounds]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_strict_compactness"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Strict convexity and constant limit]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_uniform_cut"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Uniform sections]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_uniform_volume"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Section volume]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_constant_blowup"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Blow-up limit]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_frozen_differences"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Successive replacements]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_normalized_replacements"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Common chart]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_summable_quotients"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Second quotients]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_replacement_limit"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Conditional Hessian limit]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_scaled_limit"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Elliptic limit and inner ball]({path}#L{line}) · [type]({newer}#L{idx})"
            key = "P21481.section_hessian_limit"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += f"<br>[Identifying the Hessian]({path}#L{line}) · [type]({newer}#L{idx})"
        if name == "replacement_supremum":
            key = "P21481.interior_schauder_proved"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.lstrip("@").startswith(key + " "))
            old += (f"<br>[Both Schauder estimates]({path}#L{line}) · [type]({newer}#L{idx})"
                    " · [proof outline](PHASE2.md#schauder-estimates)")
        if name == "realize_fast":
            key = "P21481.alexandrov_dirichlet_proved"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.startswith("@" + key + " "))
            old += (f"<br>[Dirichlet proof]({path}#L{line}) · [type]({newer}#L{idx})"
                    " · [proof outline](PHASE2.md#dirichlet-existence)")
        if name == "vector_variance_lemma":
            key = "P21481.scalar_brascamp_lieb_proved"
            path, line = decl[key]
            idx = next(i for i, t in enumerate(new_lines, 1) if t.startswith("@" + key + " "))
            old += (f"<br>[Scalar inequality]({path}#L{line}) · [type]({newer}#L{idx})"
                    " · [proof outline](PHASE2.md#scalar-variance)")
        if name in laws:
            n, idx = laws[name]
            file, loc = decl["P21481." + n]
            old = f"**[from the law]({file}#L{loc})** · [type]({newer}#L{idx}) · original {old}"
        if name not in updated:
            return old
        current, start = updated[name]
        src, row = decl["P21481." + current]
        return (f"**[stronger proof]({src}#L{row})** · [type]({newer}#L{start})"
                f" · {old}" if name in laws else
                f"**[stronger proof]({src}#L{row})** · [type]({newer}#L{start}) · original {old}")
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
        out.append(f"| **{kind.title()} {numbers[loc]} · {topic}**<br>`{label}` | {loc} | {'<br>'.join(links)} |")
    require(not found, "unlisted statements")
    hashes.extend(f"{sha256(p.read_bytes()).hexdigest()}  sections/{p.name}" for p in files)
    intro = " ".join((sections / "introduction.tex").read_text().splitlines()[318:323])
    require(all(t in intro for t in ("moment-free form", "unique on", "Lebesgue almost everywhere")),
            "changed transport statement")
    proof, num = decl["P21481.rank_data_unique"]
    typ = next(i for i, line in enumerate(new_lines, 1) if line.startswith("@P21481.rank_data_unique "))
    approx, start = decl["P21481.rank_transport_exists_unique"]
    sig = next(i for i, line in enumerate(new_lines, 1)
               if line.startswith("@P21481.rank_transport_exists_unique "))
    out += ["", "## Beyond the 39 results", "",
            f"**Transport uniqueness** · `introduction.tex` lines 319–323 · [Proof]({proof}#L{num}) · [Type](verification/phase2-types.txt#L{typ}) · [Argument](PHASE2.md#transport-uniqueness).", "",
            f"**Transport existence** · Same passage · [Finite targets](P21481/FiniteRankTransport.lean) · [Arbitrary laws]({approx}#L{start}) · [Type](verification/phase2-types.txt#L{sig}). [Inverse maps under absolute continuity](P21481/RankPotentialLaw.lean).", "",
            f"[Remark {numbers['range.tex 149']} · Continuation of the potential](REVIEW.md#continuation-of-the-potential) appears in `range.tex` at line 149 (`rem:extension`).", "",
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
