"""Check the project import graph and Lean axiom reports, without rebuilding dependencies."""
from __future__ import annotations
import argparse
import graphlib
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path("P21481.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(test, message):
    if not test:
        raise ValueError(message)


def inventory(paths):
    graph = {}
    declarations = {}
    for path in paths:
        module = ".".join(path.with_suffix("").parts)
        source = path.read_text(encoding="utf8")
        require(not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", source),
                f"inspect forbidden token in {path}")
        graph[module] = re.findall(r"^import (P21481(?:\.\w+)*)\s*$", source, re.M)
        for match in re.finditer(r"^(?:theorem|lemma) ([\w']+(?:\.[\w']+)*)", source, re.M):
            name = "P21481." + match[1]
            require(name not in declarations, f"duplicate theorem {name}")
            declarations[name] = (path, source.count("\n", 0, match.start()) + 1)
    expected = set(graph) - {"P21481"}
    require(set(graph["P21481"]) == expected,
            f"root import mismatch: {expected.symmetric_difference(graph['P21481'])}")
    order = list(graphlib.TopologicalSorter(graph).static_order())
    require(set(order) == set(graph), "missing dependency source")
    require(declarations, "no theorems")
    return order, declarations


def check_report(names, report):
    seen = set()
    for line in report.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        require(m is not None, f"unexpected Lean output {line!r}")
        name = m[1]
        require(name not in seen, f"duplicate report {name}")
        seen.add(name)
        deps = set(m[2].split(", ")) if m[2] else set()
        require(deps <= ALLOWED, f"{name} depends on {deps - ALLOWED}")
    require(seen == set(names), f"report mismatch: {seen.symmetric_difference(names)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="inspect an existing report only")
    parser.add_argument("--order", action="store_true", help="print dependency order only")
    args = parser.parse_args()
    modules, names = inventory([ROOT, *sorted(Path("P21481").rglob("*.lean"))])
    if args.order:
        print(*modules, sep="\n")
        return
    if args.report:
        report = args.report.read_text(encoding="utf8")
    else:
        subprocess.run(["lake", "build", "P21481"], check=True)
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "Audit.lean"
            src.write_text("import P21481\n" + "".join(f"#print axioms {n}\n" for n in names))
            report = subprocess.check_output(["lake", "env", "lean", str(src)], text=True)
    check_report(names, report)
    print(f"Checked {len(modules) - 1} modules plus root and {len(names)} theorem reports")


if __name__ == "__main__":
    main()
