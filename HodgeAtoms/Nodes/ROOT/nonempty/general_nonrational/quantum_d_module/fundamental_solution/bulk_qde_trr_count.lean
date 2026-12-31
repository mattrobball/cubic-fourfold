module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

public section

namespace HodgeAtoms

/-- Counting subsets of the positions of a word `w` with a prescribed content:
if `m` is the content count of `w` (each letter `j` occurs `m j` times) and
`pw2 ≤ m`, then the subsets `S` of positions whose content is `pw2` are in
bijection with the families choosing, for each letter `j`, a `pw2 j`-element
subset of the fiber `w ⁻¹' {j}`; hence their number is the product over the
support of `m` of the binomial coefficients `(m j).choose (pw2 j)`. -/
theorem bulkQDETRRCount {n : ℕ} {I : Type*} [DecidableEq I] [Fintype I]
    (w : Fin n → I) (m pw2 : I →₀ ℕ)
    (hm : m = ∑ p : Fin n, Finsupp.single (w p) 1)
    (hpw : ∀ j, pw2 j ≤ m j) :
    ((Finset.univ.powerset).filter
        (fun S => (∑ p ∈ S, Finsupp.single (w p) 1) = pw2)).card =
      ∏ j ∈ m.support, (m j).choose (pw2 j) := by
  classical
  set fiber : I → Finset (Fin n) :=
    fun j => Finset.univ.filter (fun p => w p = j) with hfiber
  have hcontent : ∀ (S : Finset (Fin n)) (j : I),
      (∑ p ∈ S, Finsupp.single (w p) 1) j = (S ∩ fiber j).card := by
    intro S j
    rw [Finsupp.finsetSum_apply]
    have h1 : S ∩ fiber j = S.filter (fun p => w p = j) := by
      ext p
      simp [hfiber]
    rw [h1, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finsupp.single_apply]
  have hm_apply : ∀ j, m j = (fiber j).card := by
    intro j
    calc m j = (∑ p : Fin n, Finsupp.single (w p) 1) j := by rw [hm]
      _ = (Finset.univ ∩ fiber j).card := hcontent _ _
      _ = (fiber j).card := by simp
  have hInter : ∀ (T : I → Finset (Fin n)), (∀ j, T j ⊆ fiber j) → ∀ j,
      (Finset.univ.biUnion T) ∩ fiber j = T j := by
    intro T hTsub j
    ext p
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      hfiber, Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, hpTk⟩, hpj⟩
      have hk : w p = k := by
        have hmem := hTsub k hpTk
        simpa [hfiber] using hmem
      have hkj : k = j := by rw [← hk, hpj]
      exact hkj ▸ hpTk
    · intro hp
      have hmem := hTsub j hp
      refine ⟨⟨j, hp⟩, ?_⟩
      simpa [hfiber] using hmem
  have hcard : ((Finset.univ.powerset).filter
        (fun S => (∑ p ∈ S, Finsupp.single (w p) 1) = pw2)).card =
      (Fintype.piFinset (fun j => (fiber j).powersetCard (pw2 j))).card := by
    apply Finset.card_bij' (fun S _ => fun j => S ∩ fiber j)
      (fun T _ => Finset.univ.biUnion T)
    · intro S hS
      have hSc : (∑ p ∈ S, Finsupp.single (w p) 1) = pw2 :=
        (Finset.mem_filter.mp hS).2
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, ?_⟩
      rw [← hcontent S j, hSc]
    · intro T hT
      rw [Fintype.mem_piFinset] at hT
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hTsub : ∀ j, T j ⊆ fiber j := fun j =>
        (Finset.mem_powersetCard.mp (hT j)).1
      ext j
      rw [hcontent, hInter T hTsub j,
        (Finset.mem_powersetCard.mp (hT j)).2]
    · intro S hS
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
        hfiber, Finset.mem_filter]
      constructor
      · rintro ⟨j, hpS, -⟩
        exact hpS
      · intro hp
        exact ⟨w p, hp, rfl⟩
    · intro T hT
      rw [Fintype.mem_piFinset] at hT
      funext j
      exact hInter T (fun j => (Finset.mem_powersetCard.mp (hT j)).1) j
  rw [hcard, Fintype.card_piFinset]
  simp only [Finset.card_powersetCard]
  calc (∏ j : I, (fiber j).card.choose (pw2 j))
      = ∏ j ∈ m.support, (fiber j).card.choose (pw2 j) := by
        refine (Finset.prod_subset (Finset.subset_univ m.support) ?_).symm
        intro j _ hjnot
        have hmj : m j = 0 := by
          by_contra hne
          exact hjnot (Finsupp.mem_support_iff.mpr hne)
        have hpwj : pw2 j = 0 := Nat.eq_zero_of_le_zero (hmj ▸ hpw j)
        rw [← hm_apply j, hmj, hpwj]
        exact Nat.choose_zero_right 0
    _ = ∏ j ∈ m.support, (m j).choose (pw2 j) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [← hm_apply j]

end HodgeAtoms
