# Review edition checkpoint — 2026-12-13

## Build and provenance

The exact committed TeX source at c14695a16e9fdfbf8044995468f106d46c87aced was recovered via GitHub and copied to the local TeX environment. Git blob hash matches 358e1a16ea01414d3423802d6720e2eb3fae0c54. Two runs of `pdflatex -interaction=nonstopmode -halt-on-error balanced-wirings.tex` completed successfully; final log contains no errors, warnings, unresolved citations, overfull or underfull boxes. All eight A4 pages were rasterized and inspected as a contact sheet. The earlier nine-page version left two references on an otherwise empty final page; the final version uses 25 mm margins and compact bibliography, resolving that. PDF delivered through chat, not committed as binary.

SHA-256 of TeX: 9e3f29a3b3c3688bc97c9478161be34dd1bc264e9c0ac45630f766a7210d8f2a
SHA-256 of PDF: 0db0a1550ae7505b2bca368fc35a7d20c04b05b18cb7017e75aab2c6679fc8a8

All nine local reproduction sources were also rechecked with git hash-object against the recorded branch blob hashes, and the retained execution outputs inspected. This is a check of the earlier actual reruns, not a tenth experiment. Study 26's executable checks the earlier nondeterministic reduction, not the deterministic one-hole refinement, which remains a hand proof. No Lean certification.

## Editorial proof audit

- Explicitly state coincident variable sets, linearity on both sides and the nonempty ground signature. Empty wiring has no cycle.
- Make the equivalence with ABPS nilpotency explicit: nonzero products of indexed flows correspond to jointly unifiable chains and hence finite ground paths. Nilpotency means a uniform bound, not merely termination from a specified start. Height truncation preserves paths, so the finite graph decides non-nilpotency.
- Specify ground layered reachability waiting edges, protected suffix and base invariant in the weighted one-hole grammar, and nonnegative capped dual values (including unreachable nonterminals).
- Give the actual left transfer rule and total virtual tape at cut j; a successful two-stack move preserves every prescribed slot except the explicit write, even on malformed tails. The clock therefore increases on every completed non-reset dispatch. 
- Include the explicit uniform existential compression table; distinguish exact rule words from proof certificates and exponential-in-parameter lower bounds from superpolynomial-in-input guarantees.
- Cite Paper III's signed-interface/finiteness conventions at pinned commit 76370b85, ordinary zippers, general grammar certificates and compression bounds.

No counterexample found in this editorial audit. This is not an independent certification of every proof.

## Literature comparison

- ABPS 2014, arXiv:1406.2110, Lemma 20 and Theorem 34: finite separating graph and fixed-observation complexity. Their height and arity stay fixed when the input word varies. H4 is a combined complexity problem for the entire explicit wiring.
- Bagnol, On the Resolution Semiring (2014), printed p. 76 (Perspectives): https://www.normalesup.org/~bagnol/phd/these_screen.pdf. The proposed extension to PSPACE refers to growth of the computation space with maximal arity. It is not a theorem for linear balanced flows at fixed binary arity with a cap of two or three variables. Credit it explicitly as prior motivation.
- ABS, Memoization for Unary Logic Programming / Unary Resolution, Theorem 4.10 and Remark 4.11 (arXiv conference version IV.10/IV.11): polynomial unary Stack nilpotency with no fixed input height after flattening. H4's finite frame/ground-base turn translation must remain explicit.
- Barguñó, Godoy, Huntingford, Tiwari, LMCS 2010, Theorem 7.1: actual reduction from intersection nonemptiness of word automata uses contextual generation of arguments of an n-ary symbol h and nonlinear left-hand equality test h(x,...,x) -> c, erasing x. That construction is not in H4's linear, nonerasing, fixed binary root fragment. This is not a proof of originality.
- Added attribution for Huet's zipper, Chistikov–Majumdar–Schepper's CFL certificates, Kociumaka–Navarro–Prezza's substring complexity, Ganardi–Hucke–Lohrey–Noeth's tree/preorder grammar comparison. These are prior methods, not H4 contributions.
- Primary PDF extracted text available for ABPS, ABS, thesis and Barguñó et al.; requested page screenshots failed. Remaining proof-level priority work includes earlier Godoy–Tiwari contextual systems, broader rewriting and logic-programming complexity literature, and later related resolution algebra literature. No claim of exhaustive search.

## Independent review packet

Review the typeset manuscript and adjacent detailed proof notes/reproduction source. In particular ask an outside reader to try to falsify:
1. The exact-return lemma for binary one-hole turns, including cuts inside a ground equality macro, and the legal-suffix argument for positive diagonal summaries.
2. Protected-fork transport under arbitrary linear nonerasing two-variable rules, and the polynomial node bound after height truncation.
3. The two-stack virtual tape invariant and the three-variable boundary/rank/reset proof on every arbitrary malformed start.
4. Fixed-signature decoder reflection and the quantification of the exact indexed witness and linear tree grammar lower bounds.
5. The legal signed-interface reduction in both directions and prior-art positioning.

The unbounded classification, compression and restricted finiteness observation remain a hand-proof theorem candidate. The bounded-length table stays in the dossier. Mechanization and external expert review remain open; no reviewer contacted, no authorship assigned and no submission made. No further serial H5 or E5 studies recommended. No changes to main, trilogy or core calculus.