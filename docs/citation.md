# How to cite

The repository is a living research corpus. Cite the specific artifact and version that you used. A citation is not evidence that a theorem is correct, and a draft citation is not a claim of journal publication.

## A mathematical result

Prefer the paper's own citable preprint or published article once one exists. Until then, identify the manuscript as a working draft, giving the author(s) named in that version, the title, the commit SHA or release tag, and the stable result ID from its ledger (as well as the theorem number if helpful).

The four current manuscript titles are:

- *A Theory of Compositional Interaction I: Structure*
- *A Theory of Compositional Interaction II: Algebra*
- *A Theory of Compositional Interaction III: Logic*
- *A Theory of Compositional Interaction IV: Resources*

For example, the following is a template, not a citation to a released version:

```bibtex
@unpublished{arakaki-compositional-interaction-i,
  author = {Arakaki, Rin},
  title = {A Theory of Compositional Interaction I: Structure},
  note = {Working draft, commit <full SHA>, result <stable ID>},
  year = {<year of snapshot>},
  url = {<permalink to the exact artifact>}
}
```

Replace the placeholders with the actual snapshot values. Verify authorship from the manuscript itself. Stable IDs are in `tex/<paper>/ledger/results.md` and survive renumbering.

## The formalisation and tools

Cite the repository as research software under **Rin Arakaki**, with the repository hosted by Synthetic Research, using the exact release tag or full commit SHA. The author of a particular paper remains the human author or authors named in that paper. If a DOI is assigned to a later release, prefer its version-specific DOI. Include the paper citation separately when relying on its mathematics. For a Lean theorem, include the fully qualified declaration name at that version and the paper result ID when known.

To obtain a commit permalink on GitHub, navigate to the source at the desired commit rather than linking to the moving `main` branch.

```bibtex
@software{transcendental-syntax,
  author = {Arakaki, Rin},
  title = {Transcendental Syntax},
  version = {<release tag or full SHA>},
  year = {<year of snapshot>},
  url = {<permalink or version-specific DOI>}
}
```

## Corrections and credit

Cite the earlier literature when using an idea from the reference calculus or an existing mathematical result. If a result or attribution changes, cite the corrected version and note the prior one where relevant.

No DOI or release identifier is asserted here until one has actually been assigned. The repository's research release policy records what must be reviewed before such a release.
