# Papers

The four papers of *A Theory of Compositional Interaction*, Paper I's two companion documents, and the results ledger.

| Folder | Document |
| --- | --- |
| `structure/` | *A Theory of Compositional Interaction I: Structure* |
| `algebra/` | *A Theory of Compositional Interaction II: Algebra* |
| `logic/` | *A Theory of Compositional Interaction III: Logic* |
| `resources/` | *A Theory of Compositional Interaction IV: Resources* |
| `maximality-supplement/` | *Composition under Structural Maximality*, a supplement to Paper I |
| `sources-note/` | *Where the Sources' Statements Fail*, a companion note to Papers I and III |
| `ledger/` | the results ledger tool (`ledger/README.md`) |

## Building

Each document builds on its own, from its folder:

```sh
lualatex main
bibtex main
lualatex main
lualatex main
```

Building one document needs no other folder.

## The ledger

Each paper's `ledger/` lists its numbered results with stable ids and the Lean declarations behind them. CI runs `python3 -I tex/ledger/ledger.py check tex/<paper>` for every paper with a ledger, and the ledger's own tests (`.github/workflows/ledger.yaml`). `ledger/README.md` explains the rest.

## History

Until December 2026 each paper lived on its own branch: `paper/structure`, `paper/algebra`, `paper/logic` and `paper/resources`. Those branches are kept, with their history, including the earlier manuscripts that are not on main. The tags `papers-before-main/structure`, `papers-before-main/algebra`, `papers-before-main/logic` and `papers-before-main/resources` mark the commits these folders were copied from.
