module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An equivariant arrow that is invertible between the character summands
of its ends has a cone on which an induced operator is invertible: the
cone carries no part of the character. -/
theorem bigJFixed_moving_cut {S T X D : C} (r : S ⟶ T) (s : S ⟶ S) (t : T ⟶ T)
    (h : s ≫ r = r ≫ t) (Rs : Retract X S) (Rd : Retract D T)
    (hs : bigJFixed_spectral_retract s Rs) (ht : bigJFixed_spectral_retract t Rd)
    (hf : IsIso (Rs.i ≫ r ≫ Rd.r)) :
    ∃ (K : C) (l : K ⟶ S) (δ : T ⟶ K⟦(1 : ℤ)⟧) (k : K ⟶ K),
      Triangle.mk l r δ ∈ distTriang C ∧ k ≫ l = l ≫ s ∧ t ≫ δ = δ ≫ k⟦(1 : ℤ)⟧' ∧
      IsIso k := by
  obtain ⟨hs1, hs2, hs3⟩ := (bigJFixed_spectral_retract_iff _ _).1 hs
  obtain ⟨ht1, ht2, ht3⟩ := (bigJFixed_spectral_retract_iff _ _).1 ht
  obtain ⟨K, l, δ, tri⟩ := distinguished_cocone_triangle₁ r
  have pc : r ≫ Rd.r ≫ Rd.i = Rs.r ≫ Rs.i ≫ r :=
    bigJFixed_projector_compatibility Rs Rd s t hs1 hs2 ht1 ht2 hs3 ht3 r h
  have lr : l ≫ r = 0 := comp_distTriang_mor_zero₁₂ _ tri
  have rδ : r ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ tri
  have z1 : l ≫ Rs.r = 0 := by
    have e : (l ≫ Rs.r) ≫ Rs.i ≫ r ≫ Rd.r = 0 := by
      calc (l ≫ Rs.r) ≫ Rs.i ≫ r ≫ Rd.r = l ≫ (Rs.r ≫ Rs.i ≫ r) ≫ Rd.r := by
            simp only [Category.assoc]
        _ = 0 := by
            rw [← pc]
            simp only [Category.assoc, reassoc_of% lr, zero_comp]
    exact (cancel_mono (Rs.i ≫ r ≫ Rd.r)).mp (e.trans zero_comp.symm)
  have z2 : Rd.i ≫ δ = 0 := by
    have e : (Rs.i ≫ r ≫ Rd.r) ≫ Rd.i ≫ δ = 0 := by
      calc (Rs.i ≫ r ≫ Rd.r) ≫ Rd.i ≫ δ = Rs.i ≫ (r ≫ Rd.r ≫ Rd.i) ≫ δ := by
            simp only [Category.assoc]
        _ = 0 := by
            rw [pc]
            simp only [Category.assoc, rδ, comp_zero]
    exact (cancel_epi (Rs.i ≫ r ≫ Rd.r)).mp (e.trans comp_zero.symm)
  have comm : r ≫ (t + Rd.r ≫ Rd.i) = (s + Rs.r ≫ Rs.i) ≫ r := by
    rw [Preadditive.comp_add, Preadditive.add_comp, h, pc, Category.assoc]
  obtain ⟨k, hk1, hk2⟩ := complete_distinguished_triangle_morphism₁ _ _ tri tri
    (s + Rs.r ≫ Rs.i) (t + Rd.r ≫ Rd.i) comm
  have hk1' : l ≫ (s + Rs.r ≫ Rs.i) = k ≫ l := hk1
  have hk2' : δ ≫ k⟦(1 : ℤ)⟧' = (t + Rd.r ≫ Rd.i) ≫ δ := hk2
  refine ⟨K, l, δ, k, tri, ?_, ?_, ?_⟩
  · rw [← hk1', Preadditive.comp_add, reassoc_of% z1, zero_comp, add_zero]
  · rw [hk2', Preadditive.add_comp, Category.assoc, z2, comp_zero, add_zero]
  · let φ : Triangle.mk l r δ ⟶ Triangle.mk l r δ :=
      { hom₁ := k
        hom₂ := s + Rs.r ≫ Rs.i
        hom₃ := t + Rd.r ≫ Rd.i
        comm₁ := hk1'
        comm₂ := comm
        comm₃ := hk2' }
    exact isIso₁_of_isIso₂₃ φ tri tri hs3 ht3

end HodgeAtoms.Stack
