module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Sections over an open `UB` of the base propagate along a chain of partial isomorphisms
over the base: if `s₀` is a section over `UB` of `g 0` with range `U 0`, and each partial
isomorphism `f j` carries `U j` to `U (j+1)` (through the auxiliary points `O j`), then every
`g k` has a section over `UB` with range `U k`. -/
theorem exists_sections_of_partialIso_chain {m : ℕ} {B : Scheme}
    (W : Fin (m + 1) → Scheme) (g : ∀ k, W k ⟶ B)
    (f : ∀ j : Fin m, (W j.castSucc).PartialIso (W j.succ))
    (hf : ∀ j, (f j).iso.hom ≫ (f j).target.ι ≫ g j.succ = (f j).source.ι ≫ g j.castSucc)
    (O : Fin m → Scheme) (l : ∀ j, O j ⟶ (f j).source.toScheme)
    (a : ∀ j, O j ⟶ W j.castSucc) (b : ∀ j, O j ⟶ W j.succ)
    (ha : ∀ j, l j ≫ (f j).source.ι = a j)
    (hb : ∀ j, l j ≫ (f j).iso.hom ≫ (f j).target.ι = b j)
    (S : ∀ j, Set (O j)) (U : ∀ k, Set (W k))
    (haS : ∀ j, a j '' S j = U j.castSucc) (hbS : ∀ j, b j '' S j = U j.succ)
    (UB : B.Opens)
    (h0 : ∃ s : UB.toScheme ⟶ W 0, s ≫ g 0 = UB.ι ∧ Set.range s = U 0) :
    ∀ k, ∃ s : UB.toScheme ⟶ W k, s ≫ g k = UB.ι ∧ Set.range s = U k := by
  intro k
  induction k using Fin.induction with
  | zero => exact h0
  | succ j ih =>
    obtain ⟨s, hs, hr⟩ := ih
    have hsub : Set.range s ⊆ Set.range (f j).source.ι := by
      rw [hr, ← haS j]
      rintro _ ⟨z, -, rfl⟩
      refine ⟨l j z, ?_⟩
      rw [← ha j]
      rfl
    obtain ⟨t, ht⟩ : ∃ t : UB.toScheme ⟶ (f j).source.toScheme, t ≫ (f j).source.ι = s :=
      ⟨IsOpenImmersion.lift (f j).source.ι s hsub, IsOpenImmersion.lift_fac _ _ _⟩
    refine ⟨t ≫ (f j).iso.hom ≫ (f j).target.ι, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hf j, ← Category.assoc, ht, hs]
    · have key : ∀ (x : UB.toScheme) (z : O j), s x = a j z →
          (t ≫ (f j).iso.hom ≫ (f j).target.ι) x = b j z := by
        intro x z hxz
        have h1 : (f j).source.ι (t x) = s x := by
          rw [← ht]
          rfl
        have h2 : (f j).source.ι (l j z) = a j z := by
          rw [← ha j]
          rfl
        have htx : t x = l j z :=
          (f j).source.ι.isOpenEmbedding.injective (h1.trans (hxz.trans h2.symm))
        rw [← hb j]
        change (f j).target.ι ((f j).iso.hom (t x)) =
          (f j).target.ι ((f j).iso.hom (l j z))
        rw [htx]
      rw [← hbS j]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        have : s x ∈ a j '' S j := by
          rw [haS j, ← hr]
          exact ⟨x, rfl⟩
        obtain ⟨z, hz, hzx⟩ := this
        exact ⟨z, hz, (key x z hzx.symm).symm⟩
      · rintro ⟨z, hz, rfl⟩
        have : a j z ∈ Set.range s := by
          rw [hr, ← haS j]
          exact ⟨z, hz, rfl⟩
        obtain ⟨x, hx⟩ := this
        exact ⟨x, key x z hx⟩

end HodgeAtoms
