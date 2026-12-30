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

Comments count as whitespace, as in Lean. Header parsing fails closed: an unterminated block
comment, an `import` without a module name, or an `import` outside the module header is
reported as a violation.

With `--lean-imports FILE`, written by `CheckImports.lean --imports FILE` after the build, the
check also compares its reading of each header with Lean's, for the imports of the project's
libraries, reports every module that it reads differently, and checks the graph with the imports
that Lean read. CI runs it after each build, so no spelling of an import that Lean accepts
passes unchecked.

With `--library NAME`, the checks apply to another library of a package rooted at
PACKAGE_ROOT. For the library `TranscendentalSyntaxMathlib` of the package
`transcendental-syntax-mathlib/`, they are those above, with the folders and edges of
`PACKAGE_FOLDERS`: an edge `core:F` permits the core folder `F` and what it reaches, an edge
`core:F/M` the core module `F/M` only, and Mathlib may be imported anywhere. Another library may
put its modules anywhere under `NAME/`, each reachable from the root. In both cases a `.lean` file
directly in the package root, other than the root, is reported as a misplaced source.
Nothing else is scanned, so dependencies in `.lake/` are not.

Usage: check_import_boundary.py [--lean-imports FILE] [PACKAGE_ROOT]
       check_import_boundary.py --library NAME [--lean-imports FILE] [PACKAGE_ROOT]

PACKAGE_ROOT is the current directory by default. The core package is `transcendental-syntax/`.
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
    "Cycles": ["Execution", "Width/Chains"],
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
    "FeynmanCategories": ["ContractionSystems"],
    "ExecutionRules": ["core:Interactions/Sign"],
    "Types": [],
    "Connections": ["ExecutionRules", "Types"],
    "Graphs": [],
    "ProofNets": ["Graphs", "core:Interactions/Sign"],
    "UniformPoints": ["ProofNets"],
    "Lists/ConfigurationAlgebra": ["ContractionSystems", "core:Interactions"],
    "Lists/Families": ["Lists/ConfigurationAlgebra", "Lists/Execution/Weighted"],
    "Lists/Classical": ["Lists/ConfigurationAlgebra", "Algebra/Matrix/Boundary", "Analysis"],
    "Lists/Execution/Weighted": ["Analysis", "core:Staging/Labelled"],
    "Lists/Execution/Symmetric": ["Lists/Execution/Weighted"],
    "Lists/AtOne": ["Lists/ConfigurationAlgebra", "Lists/Execution/Weighted", "core:Ground"],
    "Lists/AtOne/Cfg": ["Lists/AtOne/Prog"],
    "Lists/AtOne/Cfg/Logic": ["Lists/AtOne/Cfg", "UniformPoints", "Types"],
    "Lists/AtOne/Graded": ["Lists/AtOne/Cfg", "Lists/Translation"],
    "Lists/AtOne/Prog": ["Lists/AtOne", "ExecutionRules"],
    "Lists/AtOne/Prog/Ranks": ["Lists/AtOne/Prog", "core:Width/BinaryClauses"],
    "Lists/AtOne/Logic": ["Lists/AtOne/Prog", "Connections", "ProofNets", "UniformPoints"],
    "Lists/Observation": ["Lists/Cycles/ReverseProbes", "core:Width/SplitScanner"],
    "Lists/Cycles": ["Lists/Translation", "Algebra/Matrix", "core:Cycles"],
    "Lists/Cycles/ReverseProbes": ["Lists/Execution/Weighted", "core:Cycles/ReverseProbes"],
    "Lists/Cycles/Counters": ["Lists/Cycles", "Algebra/Matrix/Boundary", "core:Cycles/Counters"],
    "Lists/Translation": ["Lists/Execution/Weighted", "Lists/Families"],
    "Lists/ModuloTheories": ["Lists/ConfigurationAlgebra", "EquationalTheories"],
    "EquationalTheories": ["core:Sources/RankedTerms"],
    "Unification": ["core:Terms/Unification"],
    "Width": ["core:Width/Chains", "core:Width/Patterns", "core:Staging/Contraction",
              "core:Staging/Expansion", "Unification"],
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
    """Replace Lean comments by whitespace, as Lean reads them; block comments nest, line comments
    end at a newline. Line breaks stay, so every token keeps its line."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
            out.append(" ")
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
            out.append(" ")
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            out.append(" ")
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise HeaderError("unterminated block comment")
    return "".join(out)


def header(text):
    """The modules imported by a Lean file, each with the line of its name.

    Header grammar: [module] [prelude] {[public] [meta] import [all] Name}. A name may be written
    with `«»`, as in `«TranscendentalSyntax».Terms.Term`.
    """
    tokens = [(word, number)
              for number, line in enumerate(strip_comments(text).split("\n"), 1)
              for word in line.split()]
    words = [word for word, _ in tokens]
    found, i = [], 0
    while i < len(words) and words[i] in ("module", "prelude"):
        i += 1
    while i < len(words):
        j = i
        while j < len(words) and words[j] in ("public", "meta"):
            j += 1
        if j == len(words) or words[j] != "import":
            break
        j += 1
        if j < len(words) and words[j] == "all":
            j += 1
        if j == len(words) or words[j] in ("import", "public", "meta"):
            raise HeaderError("`import` without a module name")
        found.append((words[j].replace("«", "").replace("»", ""), tokens[j][1]))
        i = j + 1
    if "import" in words[i:]:
        raise HeaderError("`import` outside the module header")
    return found


def imports(text):
    """Modules imported by a Lean file."""
    return [name for name, _ in header(text)]


def module_name(repo, path):
    return ".".join(path.relative_to(repo).with_suffix("").parts)


def import_line(text, name):
    """The line of the first import of `name`, or None."""
    return next((number for module, number in header(text) if module == name), None)


def read_lean_imports(path):
    """The imports that Lean read, from the file of `CheckImports.lean --imports FILE`: a line for
    each module, with its name and the modules it imports, separated by tabs."""
    lean = {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        if line:
            module, *imported = line.split("\t")
            lean[module] = imported
    return lean


def check(repo, library=LIBRARY, lean_imports=None):
    """Return the violations of the library `library` of the package rooted at `repo`; with
    `lean_imports`, from `read_lean_imports`, also compare each header with Lean's reading."""
    # The two libraries keep their folders and their graphs; another library may use any layout
    # under its own directory.
    folders = {LIBRARY: FOLDERS, PACKAGE: PACKAGE_FOLDERS}.get(library)
    violations = []
    projects = {LIBRARY, library}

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
        if lean_imports is not None and name in lean_imports:
            ours = sorted({n for n in graph[name] if n.split(".")[0] in projects})
            leans = sorted({n for n in lean_imports[name] if n.split(".")[0] in projects})
            if ours != leans:
                report(path, f"imports {', '.join(leans) or 'nothing'} of the project as Lean "
                             f"reads it, but {', '.join(ours) or 'nothing'} as this check reads it")
            graph[name] = lean_imports[name]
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
    args, library, lean_imports = argv[1:], LIBRARY, None
    while args[:1] in (["--library"], ["--lean-imports"]):
        if len(args) < 2:
            print(f"{args[0]} needs a value", file=sys.stderr)
            return 2
        if args[0] == "--library":
            library = args[1]
        else:
            try:
                lean_imports = read_lean_imports(args[1])
            except OSError as err:
                print(f"{args[1]}: {err.strerror}", file=sys.stderr)
                return 2
        args = args[2:]
    if len(args) > 1:
        print("usage: check_import_boundary.py [--library NAME] [--lean-imports FILE] [ROOT]",
              file=sys.stderr)
        return 2
    repo = Path(args[0]) if args else Path(".")
    if not repo.is_dir():
        print(f"{repo}: not a directory", file=sys.stderr)
        return 2
    violations = check(repo.resolve(), library, lean_imports)
    for v in violations:
        print(v)
    if violations:
        print(f"{len(violations)} import-boundary violation(s).")
        return 1
    print("Import boundaries hold.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
