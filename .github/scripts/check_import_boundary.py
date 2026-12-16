#!/usr/bin/env python3
"""Check where the library's modules live and that the root reaches them.

The library `TranscendentalSyntax` is the root `TranscendentalSyntax.lean` and the
modules in seven directories of `TranscendentalSyntax/` (docs/reconstruction.md,
section 7): Terms, Interactions, Execution, Composition, Testing, Sources and
Examples.

- Every `.lean` file under `TranscendentalSyntax/` is in one of these directories,
  at any depth. A file directly under `TranscendentalSyntax/`, or in another
  directory, is reported, even when its name is a directory's, such as
  `TranscendentalSyntax/Execution.lean`.
- Every module is reachable from the root, because Lake builds only what the root
  reaches. The axiom audit does not rely on reachability: `CheckAxioms.lean` finds
  every module in the source tree.

Header parsing fails closed: an unterminated block comment, an `import` without a
module name, or an `import` outside the module header is reported as a violation.

With `--library NAME`, the same checks apply to another library of a package rooted at
PACKAGE_ROOT, such as the library `TranscendentalSyntaxMathlib` of the package
`transcendental-syntax-mathlib/`: the root `NAME.lean`, and modules anywhere under `NAME/`, each
reachable from the root. A `.lean` file directly in the package root, other than the root, is
reported as a misplaced source.
Nothing else is scanned, so dependencies in `.lake/` are not.

Usage: check_import_boundary.py [REPO_ROOT]
       check_import_boundary.py --library NAME [PACKAGE_ROOT]
"""
import sys
from pathlib import Path

LIBRARY = "TranscendentalSyntax"
# The directories of the library (docs/reconstruction.md, section 7).
DIRECTORIES = ("Terms", "Interactions", "Execution", "Composition", "Testing", "Sources",
               "Examples")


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


def check(repo, library=LIBRARY):
    """Return the violations of the library `library` of the package rooted at `repo`."""
    # The core library keeps its directories; another library may use any layout under its
    # own directory.
    directories = DIRECTORIES if library == LIBRARY else None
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
        parts = path.relative_to(directory).parts
        if directories is not None and (len(parts) < 2 or parts[0] not in directories):
            report(path, "is outside the library's directories ("
                         + ", ".join(directories) + ")")
        paths[module_name(repo, path)] = path
    if directories is None:
        for path in sorted(repo.glob("*.lean")):
            if path != root:
                report(path, f"is outside the library's directory {library}/")

    graph = {}
    for name, path in paths.items():
        try:
            graph[name] = imports(path.read_text(encoding="utf-8"))
        except HeaderError as err:
            report(path, err)
            graph[name] = []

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
