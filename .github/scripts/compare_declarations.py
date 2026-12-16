#!/usr/bin/env python3
"""Compare the declarations of two versions of the libraries.

Usage:

    python3 .github/scripts/compare_declarations.py --before A.tsv [B.tsv ...] --after C.tsv [D.tsv ...]

Each file is a list written by `ListDeclarations.lean`: one line `name<TAB>field<TAB>value` for each
field of each declaration. The lines of a declaration form a record, which starts with its `kind`
line. The lists of one side are read together, so a declaration may move from one library to the
other.

The two versions agree when they have the same names, and each name has the same records. A
private name, which has lost its module part, may name more than one declaration on a side; the
other side must then have the same records under it, as many times, each with its fields kept
together.

Prints the number of declarations of each kind on each side, then every difference: names only
before, names only after, and the fields that changed. Exits with status 1 if there is a
difference.
"""
import argparse
import collections
import sys


def read(paths):
    """Name -> Counter of records, each a sorted tuple of (field, value), from the lists at
    `paths`."""
    records = collections.defaultdict(collections.Counter)
    for path in paths:
        with open(path, encoding="utf-8") as handle:
            current = None
            for number, line in enumerate(handle, 1):
                line = line.rstrip("\n")
                if not line:
                    continue
                parts = line.split("\t", 2)
                if len(parts) != 3:
                    raise SystemExit(f"{path}:{number}: not of the form name<TAB>field<TAB>value")
                name, field, value = parts
                if field == "kind":
                    if current:
                        records[current[0]][tuple(sorted(current[1]))] += 1
                    current = (name, [])
                elif current is None or current[0] != name:
                    raise SystemExit(f"{path}:{number}: a record must start with its kind line")
                current[1].append((field, value))
            if current:
                records[current[0]][tuple(sorted(current[1]))] += 1
    return dict(records)


def kinds(declarations):
    """The number of declarations of each kind."""
    counts = collections.Counter()
    for records in declarations.values():
        for record, number in records.items():
            for field, value in record:
                if field == "kind":
                    counts[value] += number
    return counts


def differences(before, after):
    """The differences between two versions, as lines of text."""
    out = [f"only before: {name}" for name in sorted(before.keys() - after.keys())]
    out += [f"only after: {name}" for name in sorted(after.keys() - before.keys())]
    for name in sorted(before.keys() & after.keys()):
        old, new = before[name], after[name]
        if old != new:
            # The fields whose values differ between the records that do not match.
            unmatched = list((old - new).elements()) + list((new - old).elements())
            fields = {field for record in unmatched for field, _ in record}
            changed = [field for field in sorted(fields)
                       if len({dict(record).get(field) for record in unmatched}) > 1]
            if sum(old.values()) != sum(new.values()):
                changed.insert(0, f"{sum(old.values())} declarations before and "
                                  f"{sum(new.values())} after")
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
