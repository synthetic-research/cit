#!/usr/bin/env python3
"""Compare the declarations of two versions of the libraries.

Usage:

    python3 .github/scripts/compare_declarations.py --before A.tsv [B.tsv ...] --after C.tsv [D.tsv ...]

Each file is a list written by `ListDeclarations.lean`: one line `name<TAB>field<TAB>value` for each
field of each declaration. The lists of one side are read together, so a declaration may move from
one library to the other.

The two versions agree when they have the same names, and each name has the same fields with the
same values. A private name, which has lost its module part, may occur more than once on a side; it
must then occur as often on the other side, with the same fields.

Prints the number of declarations of each kind on each side, then every difference: names only
before, names only after, and the fields that changed. Exits with status 1 if there is a
difference.
"""
import argparse
import collections
import sys


def read(paths):
    """Name -> sorted list of (field, value), from the lists at `paths`."""
    fields = collections.defaultdict(list)
    for path in paths:
        with open(path, encoding="utf-8") as handle:
            for number, line in enumerate(handle, 1):
                line = line.rstrip("\n")
                if not line:
                    continue
                parts = line.split("\t", 2)
                if len(parts) != 3:
                    raise SystemExit(f"{path}:{number}: not of the form name<TAB>field<TAB>value")
                name, field, value = parts
                fields[name].append((field, value))
    return {name: sorted(entries) for name, entries in fields.items()}


def kinds(declarations):
    """The number of declarations of each kind."""
    counts = collections.Counter()
    for entries in declarations.values():
        for field, value in entries:
            if field == "kind":
                counts[value] += 1
    return counts


def differences(before, after):
    """The differences between two versions, as lines of text."""
    out = [f"only before: {name}" for name in sorted(before.keys() - after.keys())]
    out += [f"only after: {name}" for name in sorted(after.keys() - before.keys())]
    for name in sorted(before.keys() & after.keys()):
        if before[name] != after[name]:
            old = collections.Counter(before[name])
            new = collections.Counter(after[name])
            changed = sorted({field for field, _ in (old - new) + (new - old)})
            out.append(f"changed: {name}: {', '.join(changed)}")
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--before", nargs="+", required=True, help="lists of the old version")
    parser.add_argument("--after", nargs="+", required=True, help="lists of the new version")
    args = parser.parse_args(argv)
    before, after = read(args.before), read(args.after)
    old, new = kinds(before), kinds(after)
    for kind in sorted(old.keys() | new.keys()):
        print(f"{kind}: {old[kind]} before, {new[kind]} after")
    found = differences(before, after)
    for line in found:
        print(line)
    if found:
        print(f"{len(found)} difference(s).")
        return 1
    print(f"The {sum(old.values())} declarations agree.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
