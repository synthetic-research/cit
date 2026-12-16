import TranscendentalSyntax.Execution.Trees
import TranscendentalSyntax.Interactions.Invariance

/-!
# Rigidity of trees

An admissible interaction that is a tree has no automorphism other than the identity: every
isomorphism of it with itself fixes every instance (`Interaction.Iso.toFun_eq_self_of_isTree`).
The proof has the two steps of the paper's.

* **An automorphism that fixes one instance fixes every instance**
  (`Interaction.Iso.toFun_eq_self_of_fixes`). It keeps positions, so if it fixes an end of a link
  it fixes the occurrence there; the link at that occurrence is unique, as links are disjoint, so
  the automorphism fixes the link and its other end (`Interaction.Iso.fixes_snd_of_fixes_fst`,
  `Interaction.Iso.fixes_fst_of_fixes_snd`). The interaction is connected, so every instance is
  fixed.
* **Every automorphism of a tree fixes an instance** (`Interaction.Iso.exists_fixed_of_isTree`).
  This step replaces the centre of the tree by the displacement of an instance, as the old library
  does: by induction on the length `d` of a walk `x` from an instance `x 0` to its image.
  - A walk of length `0` ends at a fixed instance, and a walk that comes straight back somewhere
    shortens by two.
  - If the automorphism sends `x 1` to `x (d - 1)`, the walk from `x 1` to `x (d - 1)` is shorter
    by two; for `d = 1` the automorphism exchanges the ends of a link, which is impossible
    (`Interaction.Iso.not_exchanges`): that link would be its own image with its ends exchanged,
    since a tree has no parallel links, so its two ends would be one position of one clause, and
    the link would join a literal to itself, which is not complementary to itself
    (`Literal.not_complementary_self`).
  - Otherwise the walk, followed by its image, the image of that, and so on, makes walks that never
    come straight back and are arbitrarily long (`Interaction.Iso.exists_long_walk`), against the
    number of instances (`Interaction.IsWalk.lt_length_of_isTree`).

Sources. This is the paper's Lemma 4.11 (`lem:rigidity`, item F40): "A ray-injective diagram over an
objective constellation whose multigraph is a finite tree has no automorphism other than the
identity." An isomorphism (`Interaction.Iso`) keeps the clause index of each instance and carries
links to links, positions included, as the paper's isomorphisms of diagrams do (Definitions 2.6
and 2.8). Every clause is objective here by construction, since signs occur only at the head of a
literal. The lemma is stated for every admissible interaction that is a tree; it uses neither
solvability nor any completion. The step "every automorphism fixes a vertex" is proved without
the centre of a tree, through the displacement argument of the old library's
`DiagramOverIsomorphism.exists_fixed_of_not_onCycle`; the lemma there is
`DiagramOverIsomorphism.eq_refl_of_not_onCycle`. The paper's proof of the exchange case is close to
Girard's argument (Transcendental syntax I, p. 8), which the paper cites.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

namespace Iso

variable {ι : Type u} {Symbol : Type v}

/-- An isomorphism is injective on instances. -/
theorem toFun_inj {δ δ' : Interaction ι} (e : Iso δ δ') {a b : Nat}
    (ha : a < δ.instances.length) (hb : b < δ.instances.length) (h : e.toFun a = e.toFun b) :
    a = b := by
  rw [← e.left_inv a ha, ← e.left_inv b hb, h]

private theorem relabel_eq_self {f : Nat → Nat} {o : Occurrence} (h : f o.inst = o.inst) :
    o.relabel f = o := by
  cases o
  simp only [Occurrence.relabel, Occurrence.mk.injEq, and_true]
  exact h

/-! ## An automorphism that fixes one instance -/

variable {δ : Interaction ι}

/-- **An automorphism that fixes the first end of a link fixes its second end**, when links are
disjoint: it fixes the occurrence at the first end, since it keeps positions, and the link at that
occurrence is unique. -/
theorem fixes_snd_of_fixes_fst (hd : δ.endpoints.Nodup) (e : Iso δ δ) {l : Link}
    (hl : l ∈ δ.links) (h : e.toFun l.1.inst = l.1.inst) : e.toFun l.2.inst = l.2.inst := by
  have h1 : l.1.relabel e.toFun = l.1 := relabel_eq_self h
  rcases e.links_fwd l hl with h' | h'
  · rw [h1] at h'
    have hl' : (l.1, l.2.relabel e.toFun) = l := link_eq_of_mem hd h' hl (Or.inl rfl) (Or.inl rfl)
    have := congrArg (fun l : Link => l.2.inst) hl'
    simpa using this
  · rw [h1] at h'
    exact absurd rfl (fst_ne_snd hd hl h')

/-- **An automorphism that fixes the second end of a link fixes its first end**, when links are
disjoint. -/
theorem fixes_fst_of_fixes_snd (hd : δ.endpoints.Nodup) (e : Iso δ δ) {l : Link}
    (hl : l ∈ δ.links) (h : e.toFun l.2.inst = l.2.inst) : e.toFun l.1.inst = l.1.inst := by
  have h2 : l.2.relabel e.toFun = l.2 := relabel_eq_self h
  rcases e.links_fwd l hl with h' | h'
  · rw [h2] at h'
    have hl' : (l.1.relabel e.toFun, l.2) = l := link_eq_of_mem hd h' hl (Or.inr rfl) (Or.inr rfl)
    have := congrArg (fun l : Link => l.1.inst) hl'
    simpa using this
  · rw [h2] at h'
    exact absurd rfl (fst_ne_snd hd h' hl)

/-- The instances an automorphism fixes are closed under reachability, when links are disjoint. -/
theorem fixes_of_reaches (hd : δ.endpoints.Nodup) (e : Iso δ δ) {a b : Nat}
    (h : δ.Reaches a b) (ha : e.toFun a = a) : e.toFun b = b := by
  induction h with
  | refl => exact ha
  | tail _ hadj ih =>
    obtain ⟨l, hl, hj⟩ := hadj
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]
      exact fixes_snd_of_fixes_fst hd e hl (by rw [h1]; exact ih)
    · rw [← h1]
      exact fixes_fst_of_fixes_snd hd e hl (by rw [h2]; exact ih)

/-- **An automorphism of an admissible interaction that fixes one instance fixes every instance**
(the first step of the proof of the paper's Lemma 4.11, `lem:rigidity`). -/
theorem toFun_eq_self_of_fixes {P : ι → Clause Symbol} {A : Symbol → Prop}
    (hδ : δ.Admissible P A) (e : Iso δ δ) {v : Nat} (hv : v < δ.instances.length)
    (hfix : e.toFun v = v) : ∀ n < δ.instances.length, e.toFun n = n := by
  have h0 : e.toFun 0 = 0 := fixes_of_reaches hδ.disjoint e (hδ.connected v hv).symm hfix
  exact fun n hn => fixes_of_reaches hδ.disjoint e (hδ.connected n hn) h0

/-! ## Automorphisms of trees -/

/-- **No automorphism exchanges the ends of a bridge.** Its image joins the same two instances,
so it is the bridge itself, as a bridge has no parallel link; since the automorphism keeps
positions, the two ends of the bridge are then one position of one clause, and the bridge joins a
literal to a copy of itself, which is not complementary to it. -/
theorem not_exchanges {P : ι → Clause Symbol} {A : Symbol → Prop} (hδ : δ.Admissible P A)
    (e : Iso δ δ) {l : Link} (hl : l ∈ δ.links) (hb : δ.IsBridge l)
    (h1 : e.toFun l.1.inst = l.2.inst) (h2 : e.toFun l.2.inst = l.1.inst) : False := by
  have hloop : l.1.inst ≠ l.2.inst := fun h => not_isBridge_of_loop hδ.connected h hb
  have hlen := hδ.inst_lt_of_mem_links hl
  rcases e.links_fwd l hl with h' | h'
  · by_cases he : (l.1.relabel e.toFun, l.2.relabel e.toFun) = l
    · have := congrArg (fun l : Link => l.1.inst) he
      simp only [Occurrence.relabel_inst, h1] at this
      exact hloop this.symm
    · exact not_isBridge_of_parallel hδ.connected h' he
        (Or.inr ⟨by simp only [Occurrence.relabel_inst, h1],
          by simp only [Occurrence.relabel_inst, h2]⟩) hb
  · by_cases he : (l.2.relabel e.toFun, l.1.relabel e.toFun) = l
    · have hpos : l.2.pos = l.1.pos := congrArg (fun l : Link => l.1.pos) he
      have hlab := e.label l.1.inst hlen.1
      rw [h1] at hlab
      have hlit : δ.literal P l.1 = δ.literal P l.2 := by
        simp only [literal, item, hlab, hpos]
      obtain ⟨a, b, ha, hb', -, hab⟩ := hδ.complementary l hl
      rw [hlit, hb'] at ha
      cases ha
      exact Literal.not_complementary_self _ hab
    · exact not_isBridge_of_parallel hδ.connected h' he
        (Or.inl ⟨by simp only [Occurrence.relabel_inst, h2],
          by simp only [Occurrence.relabel_inst, h1]⟩) hb

/-- **Arbitrarily long walks that never come straight back**, of length `(k + 1) * d`, from a walk
`x` of length `d` from `x 0` to its image that never comes straight back, when the automorphism
does not send `x 1` to `x (d - 1)`: the walk, followed by its image, the image of that, and so on,
`k + 1` copies in all. Where two copies meet, the instances before and after the meeting are
`x (d - 1)` and the image of `x 1`, or their images, which differ. -/
theorem exists_long_walk {P : ι → Clause Symbol} {A : Symbol → Prop} (hδ : δ.Admissible P A)
    (e : Iso δ δ) {d : Nat} (hd : 1 ≤ d) {x : Nat → Nat} (hw : δ.IsWalk x d)
    (hr : ∀ i, i + 2 ≤ d → x i ≠ x (i + 2)) (hend : x d = e.toFun (x 0))
    (hturn : x (d - 1) ≠ e.toFun (x 1)) (k : Nat) :
    ∃ y : Nat → Nat, δ.IsWalk y ((k + 1) * d) ∧
      (∀ i, i + 2 ≤ (k + 1) * d → y i ≠ y (i + 2)) ∧ y 0 = x 0 ∧ y 1 = x 1 := by
  induction k with
  | zero =>
    refine ⟨x, ?_, ?_, rfl, rfl⟩
    · rw [Nat.zero_add, Nat.one_mul]
      exact hw
    · rw [Nat.zero_add, Nat.one_mul]
      exact hr
  | succ k ih =>
    obtain ⟨y, hyw, hyr, hy0, hy1⟩ := ih
    have hlen : (k + 1 + 1) * d = d + (k + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hpos : 0 < (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd
    let z : Nat → Nat := fun m => if m ≤ d then x m else e.toFun (y (m - d))
    have hlow : ∀ m, m ≤ d → z m = x m := fun m hm => ite_eq_left hm
    have hhigh : ∀ m, d ≤ m → z m = e.toFun (y (m - d)) := by
      intro m hm
      by_cases hmd : m ≤ d
      · have hm' : m = d := Nat.le_antisymm hmd hm
        subst hm'
        rw [hlow _ (Nat.le_refl _), hend, Nat.sub_self, hy0]
      · exact ite_eq_right hmd
    refine ⟨z, ?_, ?_, hlow 0 (Nat.zero_le _), hlow 1 hd⟩
    · intro m hm
      rw [hlen] at hm
      by_cases hmd : m < d
      · rw [hlow m (Nat.le_of_lt hmd), hlow (m + 1) hmd]
        exact hw m hmd
      · rw [hhigh m (by omega), hhigh (m + 1) (by omega), show m + 1 - d = m - d + 1 by omega]
        exact e.adjacent (hyw (m - d) (by omega))
    · intro m hm
      rw [hlen] at hm
      by_cases hmd : m + 2 ≤ d
      · rw [hlow m (by omega), hlow (m + 2) hmd]
        exact hr m hmd
      · by_cases hmd' : m + 1 = d
        · rw [hlow m (by omega), hhigh (m + 2) (by omega), show m + 2 - d = 1 by omega, hy1,
            show m = d - 1 by omega]
          exact hturn
        · rw [hhigh m (by omega), hhigh (m + 2) (by omega), show m + 2 - d = m - d + 2 by omega]
          intro h
          exact hyr (m - d) (by omega) (e.toFun_inj (hyw.lt_length hδ hpos (by omega))
            (hyw.lt_length hδ hpos (by omega)) h)

/-- **Every automorphism of an admissible tree fixes an instance** (the second step of the proof of
the paper's Lemma 4.11, `lem:rigidity`). By induction on the length `d` of a walk `x` from an
instance `x 0` to its image. A walk of length `0` ends at a fixed instance, and a walk that comes
straight back somewhere shortens by two. If the automorphism sends `x 1` to `x (d - 1)`, the walk
from `x 1` to `x (d - 1)` is shorter by two, or, for `d = 1`, the automorphism exchanges the ends of
a link, which `not_exchanges` excludes. Otherwise there are arbitrarily long walks that never come
straight back (`exists_long_walk`), which a tree does not have
(`IsWalk.lt_length_of_isTree`). -/
theorem exists_fixed_of_isTree {P : ι → Clause Symbol} {A : Symbol → Prop}
    (hδ : δ.Admissible P A) (ht : δ.IsTree) (e : Iso δ δ) :
    ∃ v < δ.instances.length, e.toFun v = v := by
  have main : ∀ (d : Nat) (x : Nat → Nat), x 0 < δ.instances.length → δ.IsWalk x d →
      x d = e.toFun (x 0) → ∃ v < δ.instances.length, e.toFun v = v := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro x hx0 hw hend
      by_cases h0 : d = 0
      · subst h0
        exact ⟨x 0, hx0, hend.symm⟩
      by_cases hret : ∃ i, i + 2 ≤ d ∧ x i = x (i + 2)
      · obtain ⟨i, hi, hxi⟩ := hret
        let z : Nat → Nat := fun j => if j ≤ i then x j else x (j + 2)
        have hzl : ∀ j, j ≤ i → z j = x j := fun j hj => ite_eq_left hj
        have hzh : ∀ j, ¬ j ≤ i → z j = x (j + 2) := fun j hj => ite_eq_right hj
        refine ih (d - 2) (by omega) z (by rw [hzl 0 (Nat.zero_le _)]; exact hx0) ?_ ?_
        · intro j hj
          by_cases hji : j + 1 ≤ i
          · rw [hzl j (by omega), hzl (j + 1) hji]
            exact hw j (by omega)
          · by_cases hji' : j = i
            · subst hji'
              rw [hzl j (Nat.le_refl _), hzh (j + 1) (by omega), hxi]
              exact hw (j + 2) (by omega)
            · rw [hzh j (by omega), hzh (j + 1) (by omega), show j + 1 + 2 = j + 2 + 1 by omega]
              exact hw (j + 2) (by omega)
        · rw [hzl 0 (Nat.zero_le _)]
          by_cases hdi : d - 2 ≤ i
          · rw [hzl (d - 2) hdi, show d - 2 = i by omega, hxi, show i + 2 = d by omega]
            exact hend
          · rw [hzh (d - 2) hdi, show d - 2 + 2 = d by omega]
            exact hend
      have hr : ∀ i, i + 2 ≤ d → x i ≠ x (i + 2) := fun i hi h => hret ⟨i, hi, h⟩
      by_cases hturn : x (d - 1) = e.toFun (x 1)
      · by_cases h1 : d = 1
        · subst h1
          obtain ⟨l, hl, hj⟩ := hw 0 (by omega)
          have h01 : e.toFun (x 0) = x 1 := hend.symm
          have h10 : e.toFun (x 1) = x 0 := hturn.symm
          exfalso
          rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact not_exchanges hδ e hl (ht l hl) (by rw [ha, hb]; exact h01)
              (by rw [ha, hb]; exact h10)
          · exact not_exchanges hδ e hl (ht l hl) (by rw [ha, hb]; exact h10)
              (by rw [ha, hb]; exact h01)
        · refine ih (d - 2) (by omega) (fun j => x (j + 1))
            (hδ.adjacent_lt (hw 0 (by omega))).2 (fun j hj => hw (j + 1) (by omega)) ?_
          show x (d - 2 + 1) = e.toFun (x (0 + 1))
          rw [show d - 2 + 1 = d - 1 by omega]
          exact hturn
      · obtain ⟨y, hyw, hyr, -, -⟩ :=
          exists_long_walk hδ e (by omega) hw hr hend hturn δ.instances.length
        have hlt := hyw.lt_length_of_isTree hδ ht hyr
        have hge : δ.instances.length + 1 ≤ (δ.instances.length + 1) * d :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
  have hN := hδ.length_pos
  obtain ⟨d, x, h0, hd, hw⟩ := (hδ.connected (e.toFun 0) (e.toFun_lt 0 hN)).exists_walk
  exact main d x (by rw [h0]; exact hN) hw (by rw [hd, h0])

/-- **Rigidity** (the paper's Lemma 4.11, `lem:rigidity`): an admissible interaction that is a tree
has no automorphism other than the identity. Every automorphism fixes an instance
(`exists_fixed_of_isTree`), and so fixes every instance (`toFun_eq_self_of_fixes`). -/
theorem toFun_eq_self_of_isTree {P : ι → Clause Symbol} {A : Symbol → Prop}
    (hδ : δ.Admissible P A) (ht : δ.IsTree) (e : Iso δ δ) :
    ∀ n < δ.instances.length, e.toFun n = n := by
  obtain ⟨v, hv, hfix⟩ := exists_fixed_of_isTree hδ ht e
  exact toFun_eq_self_of_fixes hδ e hv hfix

end Iso

end Interaction

end TranscendentalSyntax
