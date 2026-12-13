# Reproducibility and publication gate — 2026-12-13

This is a validation checkpoint, not a new study. Four committed sources were transcribed into a local Python 3.13.5 environment and their Git blob hashes checked against the repository before execution. All four completed normally, with no assertion failures; stdout agrees with the historical recorded outputs. No changes to the underlying source or tests were needed. Git blob hashes below identify the executed bytes, not just the filenames. These are finite tests, not proof certification.

## Fresh executions

| Script | Git blob hash | Result |
|---|---|---|
| check_invariants.py | f167b9e61327698c6b22ddb94f53e1d25935e853 | PASS |
| ts660_s25.py | 411038ee916b331cdd9ea9ed9d75d1f8fc3d5603 | PASS |
| ts660_phase_audit.py | c6b2dd9bb9f570462b8f9e3259f3e5bd75db4dc1 | PASS |
| ts660_s24.py | 532bcb361fbcdf1ee754a93843c4849e81b4173f | PASS |

Run from reproduction/ using Python 3, without -O (the scripts use assert):
python check_invariants.py
python ts660_s25.py
python ts660_phase_audit.py
python ts660_s24.py

The phase audit imports the exact Study 25 source. No dependencies beyond the standard library.

### check_invariants.py
```text
clock projection: 583 inputs; 276 successful strict increments
reset scan: 87036 inputs; 80 canonical exits
malformed navigation: 60000 inputs; 19108 exact rank changes; PASS
```

### ts660_s25.py
SHA-256: 8e01808061d2a6c94d675ccf2700d8a1be01482fffec526fb3b2eb26e400b556 (matches original 9,730-byte source).
```text
scan H 2 tree nodes 7 cycle steps 18 rules 16
scan H 3 tree nodes 15 cycle steps 38 rules 26
scan H 4 tree nodes 31 cycle steps 78 rules 38
scan H 5 tree nodes 63 cycle steps 158 rules 52
scan H 6 tree nodes 127 cycle steps 318 rules 68
scan H 7 tree nodes 255 cycle steps 638 rules 86
scan single-invalid-leaf tests: 252
machines: 13 root fixtures: 40800 visited states: 257065 rules: 1275 accepting cycles: 4
larger canonical machine checks: 30
PASS
```

### ts660_phase_audit.py
SHA-256: dd5da3db08698969fdfeadc8a091e89fe9958ad04b441437a701fe9bc6ac1edd.
```text
39 compilers, 3985 phase tags, 210 recurrent scan SCCs, 3558 pairwise guard checks
119589 starts across all phase tags (including canonical), 363385 visited states, 6 accepting cycles; PASS
```

### ts660_s24.py
SHA-256: 5f4548775099c687ea0cd2b3e9fe677da506b30b575dc3e491da724045057a1e.
```text
random directed steps: 5000 with protected cuts: 684 with cuts and hole migration: 556
largest random input: 1037 nodes; pruned: 17
full-tree fixture: 4095 nodes -> 3 nodes; cut roots: 2
PASS: transport, canonical cut, rewrite commutation, size bound
```

Not rerun in this checkpoint: Studies 23, 26, 27, standalone navigation, fixed-signature scripts and the compression-family experiments. Do not label those fresh checks. Lean and Lake are not installed in the local execution environment.

## Literature comparison and attribution

Directly inspected extracted primary-source text of:
* Aubert–Bagnol–Pistone–Seiller, Logic Programming and Logarithmic Space, arXiv:1406.2110v1 (2014), Lemma 20, Proposition 18 and Theorem 34 discussion: https://arxiv.org/pdf/1406.2110 . Lemma 20 already establishes nilpotency iff the computation graph is acyclic. Their logspace analysis fixes observation height and arity as the word varies. H4 is uniform combined complexity when the entire rule set and its height vary; the finite computation space and nilpotency/cycle criterion are prior art.
* Aubert–Bagnol–Seiller, Memoization for Unary Logic Programming: Characterizing PTIME, arXiv:1501.05104v2 (2015), Theorem IV.10 and Remark IV.11: https://arxiv.org/pdf/1501.05104 . IV.10 proves polynomial-time nilpotency on Stack at bounded height; IV.11 reduces arbitrary height to at most two at comparable size. V.6 concerns UQUERY, not the H4 arbitrary-start root-cycle problem. Unary stack memoization is prior art; the one-hole binary frame translation must handle exact ground tests and spine turns. PDF screenshot requests failed, so this comparison uses extracted text, not visual page inspection.
* Barguno–Godoy–Huntingford–Tiwari, Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories, arXiv:1006.0706, LMCS 2010: https://arxiv.org/abs/1006.0706 . Abstract reports decidability of shallow right-linear classes and PSPACE hardness for shallow right-linear contextual rewriting. Scope differs: fixed-depth shallowness, contextual rewriting and termination, versus variable-wise balance at arbitrary source height and root-cycle existence. The abstract alone does not settle priority.
* Durand–Sénizergues–Sylvestre, Termination of Linear Bounded Term Rewriting Systems, RTA 2010, DOI 10.4230/LIPIcs.RTA.2010.341: https://doi.org/10.4230/LIPIcs.RTA.2010.341 . Located bibliographic record; primary full text unavailable in this checkpoint. Do not treat as compared at proof level.

Search terms included balanced wirings nilpotency number variables, root rewriting balanced linear depth termination, shallow linear term rewriting and root termination. No identical two/three-variable classification was located in these targeted searches. This is not a comprehensive novelty search or proof of priority. In particular the contextual termination literature and Bagnol thesis perspectives still need proof-level review. The novelty claim should be limited to the candidate variable-count refinement and associated explicit compression thresholds pending that work.

## Reader-facing release gate

1. Treat manuscript.md as a review dossier, not a final paper: it combines source records and review notes, rather than a single fully integrated proof. Retrieve the original TeX draft if possible or rewrite into a coherent proof manuscript with bibliography, exact reduction statements and cited lemmas.
2. Give a human reviewer the unbounded hierarchy, protected-fork transport argument, phase-boundary/clock/reset proof, and exact one-hole periodicity; ask them to try to falsify the arbitrary-start claim. Explicitly distinguish proof audit, tested compiler and theorem mechanization.
3. Rerun remaining recovered scripts and retain actual outputs. Formalize the structural lemmas using the repository's existing term definitions when a Lean toolchain is available. No untested formalization should be recorded as verified.
4. Complete the priority search before claiming novelty or submitting. Do not restart serial H5 exploration. Keep E5 unchecked.

No external reader contacted, no PR opened, no changes to main, trilogy, or core.