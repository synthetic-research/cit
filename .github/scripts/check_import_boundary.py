#!/usr/bin/env python3
"""Check where the library's modules live, what they import, and that the root reaches them.

The library `TranscendentalSyntax` is the root `TranscendentalSyntax.lean` and the
modules in the folders of `FOLDERS` below (docs/reconstruction.md, section 7).

- Every `.lean` file under `TranscendentalSyntax/` is directly in one of these
  folders. A file directly under `TranscendentalSyntax/`, or in another folder, is
  reported, even when its name is a folder's, such as
  `TranscendentalSyntax/Execution.lean`, and so is a file in a folder that only
  groups others, such as `Width/`.
- A module imports modules of the library only from its own folder and from the
  folders that its folder reaches by the permitted edges of `FOLDERS`. This is a
  graph, not an order of folders: a folder reaches only what the mathematics
  needs. An import outside it is reported, with its line. Imports from outside
  the library are not checked here; the core's build has no dependency to take
  them from.
- Every module is reachable from the root, because Lake builds only what the root
  reaches. The axiom audit does not rely on reachability: `CheckAxioms.lean` finds
  every module in the source tree.

Header parsing fails closed: an unterminated block comment, an `import` without a
module name, or an `import` outside the module header is reported as a violation.

With `--library NAME`, the checks apply to another library of a package rooted at
PACKAGE_ROOT. For the library `TranscendentalSyntaxMathlib` of the package
`transcendental-syntax-mathlib/`, they are those above, with the folders and edges of
`PACKAGE_FOLDERS`: an edge `core:F` permits the core folder `F` and what it reaches, an edge
`core:F/M` the core module `F/M` only, and Mathlib may be imported anywhere. Another library may
put its modules anywhere under `NAME/`, each reachable from the root. In both cases a `.lean` file
directly in the package root, other than the root, is reported as a misplaced source.
Nothing else is scanned, so dependencies in `.lake/` are not.

Usage: check_import_boundary.py [REPO_ROOT]
       check_import_boundary.py --library NAME [PACKAGE_ROOT]
"""
import sys
from pathlib import Path

LIBRARY = "TranscendentalSyntax"
# The folders of the library, each with the folders it may import from directly
# (docs/reconstruction.md, section 7). A new dependency between folders is a new edge here.
FOLDERS = {
    "Terms": [],
    "Terms/Unification": ["Terms"],
    "Terms/Unification/Fuel": ["Terms/Unification"],
    "Interactions": ["Terms/Unification"],
    "Execution": ["Interactions"],
    "Execution/Labelled": ["Execution"],
    "Staging": ["Execution"],
    "Staging/Labelled": ["Staging", "Execution/Labelled"],
    "Ground": ["Execution"],
    "Width/Chains": ["Terms/Unification"],
    "Width/BinaryClauses": ["Execution", "Width/Chains"],
    "Width/Patterns": ["Ground", "Width/BinaryClauses"],
    "Width/Scanner": ["Width/BinaryClauses"],
    "Width/SplitScanner": ["Width/Scanner", "Ground"],
    "Cycles": ["Execution"],
    "Cycles/ReverseProbes": ["Cycles", "Width/BinaryClauses"],
    "Cycles/Counters": ["Cycles"],
    "Sources": ["Execution"],
    "Sources/Tests": ["Staging"],
    "Examples/Tools": ["Sources/Tests"],
    "Examples/Staging": ["Examples/Tools", "Cycles"],
    "Examples/Execution": ["Execution/Labelled"],
    "Examples/Tests": ["Examples/Tools"],
    "Examples/Encodings": ["Interactions"],
    "Audit": ["Sources", "Examples/Staging", "Examples/Tests"],
}


# The second package's library, its folders and the folders each may import from directly
# (transcendental-syntax-mathlib/README.md, section Layout). An edge `core:F` leads to the core
# folder `F` and what it reaches; an edge `core:F/M` to the core module `F/M` only. Mathlib may be
# imported anywhere.
PACKAGE = "TranscendentalSyntaxMathlib"
PACKAGE_FOLDERS = {
    "Algebra": [],
    "Algebra/Matrix": [],
    "Algebra/Matrix/Boundary": ["Algebra/Matrix"],
    "Analysis": [],
    "ContractionSystems": ["Algebra"],
    "ExecutionRules": ["core:Interactions/Sign"],
    "Types": [],
    "Connections": ["ExecutionRules", "Types"],
    "Lists/ConfigurationAlgebra": ["Algebra", "core:Interactions"],
    "Lists/Families": ["Lists/ConfigurationAlgebra"],
    "Lists/Execution/Weighted": ["Analysis", "core:Staging/Labelled"],
    "Lists/Execution/Symmetric": ["Lists/Execution/Weighted"],
    "Lists/AtOne": ["Lists/ConfigurationAlgebra", "Lists/Execution/Weighted", "core:Ground"],
    "Lists/Observation": ["Lists/Cycles/ReverseProbes", "core:Width/SplitScanner"],
    "Lists/Cycles": ["Lists/Translation", "Algebra/Matrix", "core:Cycles"],
    "Lists/Cycles/ReverseProbes": ["Lists/Execution/Weighted", "core:Cycles/ReverseProbes"],
    "Lists/Cycles/Counters": ["Lists/Cycles", "Algebra/Matrix/Boundary", "core:Cycles/Counters"],
    "Lists/Translation": ["Lists/Execution/Weighted", "Lists/Families"],
}


def reach(folder, folders=FOLDERS):
    """The folders that `folder` reaches by permitted edges, itself included."""
    seen, stack = set(), [folder]
    while stack:
        current = stack.pop()
        if current not in seen:
            seen.add(current)
            stack.extend(folders.get(current, []))
    return seen


def package_reach(folder):
    """What a folder of the second package reaches: its folders, and the core's folders and
    modules, written `core:F` and `core:F/M`."""
    seen, stack = set(), [folder]
    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)
        if current.startswith("core:"):
            target = current[len("core:"):]
            if target in FOLDERS:
                seen |= {f"core:{f}" for f in reach(target)}
        else:
            stack.extend(PACKAGE_FOLDERS.get(current, []))
    return seen


class HeaderError(Exception):
    pass


def strip_comments(text):
    """Remove Lean comments; block comments nest, line comments end at a newline."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise HeaderError("unterminated block comment")
    return "".join(out)


def imports(text):
    """Modules imported by a Lean file.

    Header grammar: [module] [prelude] {[public] [meta] import [all] Name}.
    """
    tokens = strip_comments(text).split()
    names, i = [], 0
    while i < len(tokens) and tokens[i] in ("module", "prelude"):
        i += 1
    while i < len(tokens):
        j = i
        while j < len(tokens) and tokens[j] in ("public", "meta"):
            j += 1
        if j == len(tokens) or tokens[j] != "import":
            break
        j += 1
        if j < len(tokens) and tokens[j] == "all":
            j += 1
        if j == len(tokens) or tokens[j] in ("import", "public", "meta"):
            raise HeaderError("`import` without a module name")
        names.append(tokens[j].replace("«", "").replace("»", ""))
        i = j + 1
    if "import" in tokens[i:]:
        raise HeaderError("`import` outside the module header")
    return names


def module_name(repo, path):
    return ".".join(path.relative_to(repo).with_suffix("").parts)


def import_line(text, name):
    """The number of the first line that imports `name`, or None."""
    for number, line in enumerate(text.splitlines(), 1):
        words = line.split()
        while words and words[0] in ("public", "meta"):
            words = words[1:]
        if words[:1] == ["import"]:
            words = words[1:]
            if words[:1] == ["all"]:
                words = words[1:]
            if words and words[0].replace("«", "").replace("»", "") == name:
                return number
    return None


def check(repo, library=LIBRARY):
    """Return the violations of the library `library` of the package rooted at `repo`."""
    # The two libraries keep their folders and their graphs; another library may use any layout
    # under its own directory.
    folders = {LIBRARY: FOLDERS, PACKAGE: PACKAGE_FOLDERS}.get(library)
    violations = []

    def report(path, message):
        violations.append(f"{path.relative_to(repo)}: {message}")

    root = repo / f"{library}.lean"
    directory = repo / library
    paths = {}
    if root.is_file():
        paths[library] = root
    else:
        violations.append(f"{library}.lean: the root is missing")
    for path in sorted(directory.rglob("*.lean")) if directory.is_dir() else []:
        folder = "/".join(path.relative_to(directory).parts[:-1])
        if folders is not None and folder not in folders:
            listed = "FOLDERS" if library == LIBRARY else "PACKAGE_FOLDERS"
            report(path, f"is outside the library's folders ({listed} in "
                         "check_import_boundary.py)")
        paths[module_name(repo, path)] = path
    if library != LIBRARY:
        for path in sorted(repo.glob("*.lean")):
            if path != root:
                report(path, f"is outside the library's directory {library}/")

    graph = {}
    for name, path in paths.items():
        text = path.read_text(encoding="utf-8")
        try:
            graph[name] = imports(text)
        except HeaderError as err:
            report(path, err)
            graph[name] = []
        if folders is None or name == library:
            continue
        folder = "/".join(name.split(".")[1:-1])
        allowed = reach(folder) if library == LIBRARY else package_reach(folder)
        for target in graph[name]:
            parts = target.split(".")
            target_folder = "/".join(parts[1:-1])
            if parts[0] == library:
                if target_folder in allowed:
                    continue
                place = f"{target_folder or 'the root'}/"
            elif library == PACKAGE and parts[0] == LIBRARY:
                if (f"core:{target_folder}" in allowed
                        or f"core:{'/'.join(parts[1:])}" in allowed):
                    continue
                place = f"the core's {target_folder or 'root'}/"
            else:
                continue
            number = import_line(text, target)
            where = f"{path.relative_to(repo)}:{number}" if number else str(
                path.relative_to(repo))
            violations.append(f"{where}: imports {target}, but {folder}/ does not reach {place}")

    seen, stack = set(), [library] if library in graph else []
    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)
        stack.extend(t for t in graph[current] if t in graph)
    for name in sorted(graph):
        if name not in seen:
            report(paths[name], f"is not reachable from {library}.lean, so Lake does not "
                                "build it")
    return violations


def main(argv):
    args, library = argv[1:], LIBRARY
    if args[:1] == ["--library"]:
        if len(args) < 2:
            print("--library needs a library name", file=sys.stderr)
            return 2
        library, args = args[1], args[2:]
    if len(args) > 1:
        print("usage: check_import_boundary.py [--library NAME] [ROOT]", file=sys.stderr)
        return 2
    repo = Path(args[0]) if args else Path(".")
    if not repo.is_dir():
        print(f"{repo}: not a directory", file=sys.stderr)
        return 2
    violations = check(repo.resolve(), library)
    for v in violations:
        print(v)
    if violations:
        print(f"{len(violations)} import-boundary violation(s).")
        return 1
    print("Import boundaries hold.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
