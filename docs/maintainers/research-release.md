# Research releases

The repository is public and its development branch is a working research record. A **research release** is a versioned snapshot approved for scholarly dissemination. It is not necessarily a journal publication, nor does it certify every result in the repository.

The [research tracker #675](https://github.com/synthetic-research/transcendental-syntax/issues/675) records the separate mathematical work and publication-unit decisions. A release can contain selected mature results without claiming that the whole research programme is complete.

## Release gate

Before issuing a research release or announcing its results broadly:

- Choose the release's publication units, precise headline statements and intended audience.
- For each headline result, record the exact statement, assumptions and dependence on earlier results; review correctness, originality, scope, and proof completeness. Distinguish informal proofs, Lean-checked declarations, finite computations, citations and open conjectures. A name in the ledger alone does not establish statement correspondence.
- Record proof review against the released statement and proof fingerprints; examine changes to dependencies, not just local fingerprints. Record unresolved problems and the limits of automated checking.
- Review bibliography, quotations, authorship, AI-use disclosure, contributor consent and the licensing scope.
- Build the manuscripts and relevant computational checks from the exact snapshot; pass the Lean and ledger CI, and review PDF rendering and links. Record the actual tool and library versions used.
- Prepare a release manifest identifying the commit, manuscripts, their verification status, checksums and known limitations.
- Obtain explicit owner approval of the artifact set, public claims, attribution and rights. Do not announce merely because the CI is green.

## Artifact distribution

- The [Papers workflow](https://github.com/synthetic-research/transcendental-syntax/actions/workflows/papers.yaml) builds drafts on pushes to main and pull requests and uploads expiring artifacts.
- For the first research release, choose a versioned tag on the reviewed commit. Build all included artifacts from exactly that commit. Attach PDFs, their checksums, sources (or the exact commit archive), relevant verification evidence, and the manifest to a GitHub release.
- A release remains a draft until the owner approves publishing. No workflow publishes releases automatically.
- Use stable public release links for readers; avoid expiring Actions artifacts as scholarly citations.
- Consider a suitable scholarly preprint archive for each publication unit and a version-specific archival DOI for the software/artifact bundle. Record only identifiers that actually exist.
- Never silently replace published material. Correct it in a new version, with an erratum or change record linking the earlier version; retire result IDs rather than reuse them.

## Rights and attribution

The owner confirmed that Synthetic LLC holds rights to the project's original material and authorised Apache-2.0 for original research code and CC BY 4.0 for original papers and exposition, excluding third-party material. The [repository licence](../../LICENSE.md) defines the scope; the [licensing guide](licensing.md) records the decision and remaining provenance review. Before a release, confirm which third-party materials may be distributed, relevant publication terms, and any additional contributors or provenance changes. The repository citation author is Rin Arakaki, with the repository hosted by Synthetic Research; this does not change individual paper authorship.

Verify human authorship and acknowledgements for each manuscript; describe AI assistance accurately (including mathematical exploration, drafting and verification where applicable). Do not imply that AI-generated proofs have been independently verified or that a tool is a responsible human author. Disclose material remaining uncertainty and record reviewer contributions with consent.

## Repository architecture

Keep the Lean packages separated by software dependencies and organize mathematical namespaces and modules by mathematical meaning and dependencies. The [placement plan](../placement-plan.md) describes the current architecture. The papers expose the theory; they do not determine where the Lean mathematics belongs.

A release does not require solving all open architectural questions. It does require identifying representational boundaries, correspondence theorems, and claims whose proof is not fully mechanised. Make later mathematical restructuring a separately reviewed change.

## Announcement

An announcement should link to an actual, readable, citable artifact, state its result and precise scope, identify its status, credit antecedents and invite mathematical criticism. A release and its announcement are separate decisions.
