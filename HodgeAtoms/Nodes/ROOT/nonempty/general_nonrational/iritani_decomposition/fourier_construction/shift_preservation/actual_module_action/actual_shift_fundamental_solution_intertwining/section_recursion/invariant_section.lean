module
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

public section
open CategoryTheory CategoryTheory.Preadditive

namespace HodgeAtoms
variable {C : Type*} [Category C] [Preadditive C]

/-- An endomorphism acting invertibly on each summand of a finite
decomposition is invertible. -/
theorem isIsoOfDiagonalSummands {J : Type*} [Fintype J] {M : C} (V : J → C)
    (m : ∀ j, V j ⟶ M) (r : ∀ j, M ⟶ V j)
    (hs : ∑ j, r j ≫ m j = 𝟙 M) (D : M ⟶ M)
    (d : ∀ j, V j ⟶ V j) [∀ j, IsIso (d j)]
    (hm : ∀ j, m j ≫ D = d j ≫ m j) (hr : ∀ j, D ≫ r j = r j ≫ d j) :
    IsIso D := by
  refine ⟨∑ j, r j ≫ inv (d j) ≫ m j, ?_, ?_⟩
  · simp only [comp_sum, reassoc_of% hr,
      IsIso.hom_inv_id_assoc]
    exact hs
  · simp only [sum_comp, Category.assoc, hm, IsIso.inv_hom_id_assoc]
    exact hs

/-- If a symmetry of a short exact sequence acts trivially on its quotient
and its difference from the identity acts invertibly on the subobject,
the sequence has a section invariant under every commuting symmetry acting
trivially on the quotient. -/
theorem invariantSectionOfInvertibleDifference [Balanced C] {S : ShortComplex C} (hS : S.ShortExact)
    (d : S.X₂ ⟶ S.X₂) (hg : d ≫ S.g = S.g) (a : S.X₁ ⟶ S.X₁) [IsIso a]
    (ha : S.f ≫ (d - 𝟙 _) = a ≫ S.f) :
    ∃ b : S.Splitting, ∀ t : S.X₂ ⟶ S.X₂, t ≫ S.g = S.g → d ≫ t = t ≫ d → b.s ≫ t = b.s := by
  have := hS.mono_f
  obtain ⟨l, hl⟩ := hS.exact.lift' (d - 𝟙 _) (by rw [sub_comp, hg, Category.id_comp, sub_self])
  have hfl : S.f ≫ l = a := by rw [← cancel_mono S.f, Category.assoc, hl, ha]
  let b := ShortComplex.Splitting.ofExactOfRetraction S hS.exact (l ≫ inv a)
    (by rw [← Category.assoc, hfl, IsIso.hom_inv_id]) hS.epi_g
  have hbl : b.s ≫ l = 0 := by
    rw [← cancel_mono (inv a), Category.assoc, Limits.zero_comp]
    exact b.s_r
  refine ⟨b, fun t ht hdt => ?_⟩
  have htl : (b.s ≫ t) ≫ l = 0 := by
    rw [← cancel_mono S.f, Category.assoc, hl, Limits.zero_comp]
    have hc : t ≫ (d - 𝟙 _) = (d - 𝟙 _) ≫ t := by
      rw [comp_sub, sub_comp, Category.comp_id, Category.id_comp, hdt]
    rw [Category.assoc, hc, ← hl, Category.assoc l, ← Category.assoc, hbl, Limits.zero_comp]
  have htr : (b.s ≫ t) ≫ b.r = 0 := by
    change (b.s ≫ t) ≫ l ≫ inv a = 0
    rw [← Category.assoc, htl, Limits.zero_comp]
  calc
    b.s ≫ t = (b.s ≫ t) ≫ (b.r ≫ S.f + S.g ≫ b.s) := by rw [b.id, Category.comp_id]
    _ = b.s := by rw [comp_add, ← Category.assoc, htr, Limits.zero_comp, zero_add,
      Category.assoc, reassoc_of% ht, b.s_g_assoc]

end HodgeAtoms
