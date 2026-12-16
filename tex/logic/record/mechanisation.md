# Lean declarations of Paper III

This record belongs to *A Theory of Compositional Interaction III: Logic*
(Paper III). Paper III proves its results by hand. Two of them are also
proved in the Lean library of this repository, at commit `8438f77d` of `main`, which Paper I describes in its
appendix "Mechanisation and computed checks". The status comment after
each of them in the source of Paper III names the same declarations.

| Result of Paper III | Lean declarations | What Lean proves |
| --- | --- | --- |
| Fact "Tidy unifiers" | `Contraction.exists_tidy_principal`, `Contraction.tidy_unique` (file `contraction/Contraction/Unifier.lean`) | (1) a solvable finite system of equations has a tidy principal unifier; (2) two tidy principal unifiers differ by a renaming that permutes the variables of the system |
| Lemma "Free action" | `Contraction.Interaction.Iso.eq_refl_of_apply_eq`, `Contraction.Interaction.autCard_le` (file `contraction/Contraction/Measurement.lean`) | an automorphism of a connected interaction that fixes one instance is the identity; the number of automorphisms is at most the number of instances of any index that occurs |

No other result of Paper III has a Lean proof. Its computed checks are
described in `computed-checks.md`.
