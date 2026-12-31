module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]

/-- If `d + π` is invertible for an idempotent `π` with `d ≫ π = 0`, then the complementary
projector `𝟙 - π` kills every map that `d` kills. -/
theorem bigJFixed_spectral_complement_kill {D H : C} {d π : D ⟶ D} (m : D ⟶ H)
    (hπ : π ≫ π = π) (h₂ : d ≫ π = 0) (h₃ : IsIso (d + π)) (hm : d ≫ m = 0) :
    (𝟙 D - π) ≫ m = 0 := by
  have := h₃
  have hu : (d + π) ≫ (𝟙 D - π) = d := by
    rw [Preadditive.comp_sub, Category.comp_id, Preadditive.add_comp, h₂, hπ, zero_add,
      add_sub_cancel_right]
  rw [← cancel_epi (d + π), comp_zero, ← Category.assoc, hu, hm]

/-- Two operators `z`, `z'` that both vanish after `m` and agree on every map killed by `m`:
the complement of the fourth-power spectral summand of `z` does not meet that of `z'`. -/
theorem bigJFixed_spectral_complement_zero {D H : C} {m : D ⟶ H} {z z' : D ⟶ D}
    (hz : z ≫ m = 0)
    (hker : ∀ ⦃W : C⦄ (s : W ⟶ D), s ≫ m = 0 → s ≫ z = s ≫ z')
    {I I' : C} {P : Retract I D} {P' : Retract I' D}
    (hP : bigJFixed_spectral_retract ((z ≫ z) ≫ z ≫ z) P)
    (hP' : bigJFixed_spectral_retract ((z' ≫ z') ≫ z' ≫ z') P') :
    (𝟙 D - P.r ≫ P.i) ≫ P'.r ≫ P'.i = 0 := by
  obtain ⟨a₁, a₂, a₃⟩ := (bigJFixed_spectral_retract_iff _ P).1 hP
  obtain ⟨-, b₂, -⟩ := (bigJFixed_spectral_retract_iff _ P').1 hP'
  have he : (P.r ≫ P.i) ≫ P.r ≫ P.i = P.r ≫ P.i := by
    rw [Category.assoc, P.retract_assoc]
  have h₂ : ((z ≫ z) ≫ z ≫ z) ≫ P.r ≫ P.i = 0 := by
    rw [← Category.assoc, a₂, zero_comp]
  have h₁ : (P.r ≫ P.i) ≫ (z ≫ z) ≫ z ≫ z = 0 := by
    rw [Category.assoc, a₁, comp_zero]
  have hdm : ((z ≫ z) ≫ z ≫ z) ≫ m = 0 := by
    simp only [Category.assoc, hz, comp_zero]
  have hq := bigJFixed_spectral_complement_kill m he h₂ a₃ hdm
  have e1 := hker _ hq
  have e2 := hker ((𝟙 D - P.r ≫ P.i) ≫ z) (by rw [Category.assoc, hz, comp_zero])
  have e3 := hker (((𝟙 D - P.r ≫ P.i) ≫ z) ≫ z) (by simp only [Category.assoc, hz, comp_zero])
  have e4 := hker ((((𝟙 D - P.r ≫ P.i) ≫ z) ≫ z) ≫ z)
    (by simp only [Category.assoc, hz, comp_zero])
  have hd : (𝟙 D - P.r ≫ P.i) ≫ ((z' ≫ z') ≫ z' ≫ z') =
      (𝟙 D - P.r ≫ P.i) ≫ ((z ≫ z) ≫ z ≫ z) := by
    calc (𝟙 D - P.r ≫ P.i) ≫ ((z' ≫ z') ≫ z' ≫ z')
        = ((((𝟙 D - P.r ≫ P.i) ≫ z') ≫ z') ≫ z') ≫ z' := by simp only [Category.assoc]
      _ = ((((𝟙 D - P.r ≫ P.i) ≫ z) ≫ z) ≫ z) ≫ z := by rw [← e1, ← e2, ← e3, ← e4]
      _ = _ := by simp only [Category.assoc]
  have hqd : (𝟙 D - P.r ≫ P.i) ≫ ((z ≫ z) ≫ z ≫ z) = (z ≫ z) ≫ z ≫ z := by
    rw [Preadditive.sub_comp, Category.id_comp, h₁, sub_zero]
  refine bigJFixed_spectral_complement_kill (P'.r ≫ P'.i) he h₂ a₃ ?_
  calc ((z ≫ z) ≫ z ≫ z) ≫ P'.r ≫ P'.i
      = ((𝟙 D - P.r ≫ P.i) ≫ ((z ≫ z) ≫ z ≫ z)) ≫ P'.r ≫ P'.i := by rw [hqd]
    _ = ((𝟙 D - P.r ≫ P.i) ≫ ((z' ≫ z') ≫ z' ≫ z')) ≫ P'.r ≫ P'.i := by rw [hd]
    _ = (𝟙 D - P.r ≫ P.i) ≫ (((z' ≫ z') ≫ z' ≫ z') ≫ P'.r) ≫ P'.i := by
        simp only [Category.assoc]
    _ = 0 := by rw [b₂, zero_comp, comp_zero]

/-- Complements of two retracts of one object whose complementary projectors do not meet the
other retract are isomorphic. -/
theorem bigJFixed_spectral_complement_iso {D I I' C₁ C₂ : C}
    [HasBinaryBiproduct I C₁] [HasBinaryBiproduct I' C₂]
    {P : Retract I D} {P' : Retract I' D}
    (k : I ⊞ C₁ ≅ D) (k' : I' ⊞ C₂ ≅ D)
    (hi : biprod.inl ≫ k.hom = P.i) (hr : k.inv ≫ biprod.fst = P.r)
    (hi' : biprod.inl ≫ k'.hom = P'.i) (hr' : k'.inv ≫ biprod.fst = P'.r)
    (h : (𝟙 D - P.r ≫ P.i) ≫ P'.r ≫ P'.i = 0)
    (h' : (𝟙 D - P'.r ≫ P'.i) ≫ P.r ≫ P.i = 0) : Nonempty (C₁ ≅ C₂) := by
  have hq : k.inv ≫ biprod.snd ≫ biprod.inr ≫ k.hom = 𝟙 D - P.r ≫ P.i := by
    have t : k.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ k.hom = 𝟙 D := by
      rw [biprod.total, Category.id_comp, Iso.inv_hom_id]
    rw [Preadditive.add_comp, Preadditive.comp_add] at t
    simp only [Category.assoc] at t
    rw [eq_sub_iff_add_eq, ← hr, ← hi, ← t, add_comm]
    simp only [Category.assoc]
  have hq' : k'.inv ≫ biprod.snd ≫ biprod.inr ≫ k'.hom = 𝟙 D - P'.r ≫ P'.i := by
    have t : k'.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ k'.hom = 𝟙 D := by
      rw [biprod.total, Category.id_comp, Iso.inv_hom_id]
    rw [Preadditive.add_comp, Preadditive.comp_add] at t
    simp only [Category.assoc] at t
    rw [eq_sub_iff_add_eq, ← hr', ← hi', ← t, add_comm]
    simp only [Category.assoc]
  have s : (biprod.inr ≫ k.hom) ≫ (𝟙 D - P.r ≫ P.i) = biprod.inr ≫ k.hom := by
    rw [← hq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, biprod.inr_snd_assoc]
  have s' : (biprod.inr ≫ k'.hom) ≫ (𝟙 D - P'.r ≫ P'.i) = biprod.inr ≫ k'.hom := by
    rw [← hq']
    simp only [Category.assoc, Iso.hom_inv_id_assoc, biprod.inr_snd_assoc]
  have a : (biprod.inr ≫ k.hom) ≫ (𝟙 D - P'.r ≫ P'.i) = biprod.inr ≫ k.hom := by
    calc (biprod.inr ≫ k.hom) ≫ (𝟙 D - P'.r ≫ P'.i)
        = ((biprod.inr ≫ k.hom) ≫ (𝟙 D - P.r ≫ P.i)) ≫ (𝟙 D - P'.r ≫ P'.i) := by rw [s]
      _ = (biprod.inr ≫ k.hom) ≫ ((𝟙 D - P.r ≫ P.i) ≫ (𝟙 D - P'.r ≫ P'.i)) :=
          Category.assoc _ _ _
      _ = (biprod.inr ≫ k.hom) ≫ (𝟙 D - P.r ≫ P.i) := by
          rw [Preadditive.comp_sub (𝟙 D - P.r ≫ P.i), Category.comp_id, h, sub_zero]
      _ = _ := s
  have a' : (biprod.inr ≫ k'.hom) ≫ (𝟙 D - P.r ≫ P.i) = biprod.inr ≫ k'.hom := by
    calc (biprod.inr ≫ k'.hom) ≫ (𝟙 D - P.r ≫ P.i)
        = ((biprod.inr ≫ k'.hom) ≫ (𝟙 D - P'.r ≫ P'.i)) ≫ (𝟙 D - P.r ≫ P.i) := by rw [s']
      _ = (biprod.inr ≫ k'.hom) ≫ ((𝟙 D - P'.r ≫ P'.i) ≫ (𝟙 D - P.r ≫ P.i)) :=
          Category.assoc _ _ _
      _ = (biprod.inr ≫ k'.hom) ≫ (𝟙 D - P'.r ≫ P'.i) := by
          rw [Preadditive.comp_sub (𝟙 D - P'.r ≫ P'.i), Category.comp_id, h', sub_zero]
      _ = _ := s'
  refine ⟨⟨(biprod.inr ≫ k.hom) ≫ k'.inv ≫ biprod.snd,
    (biprod.inr ≫ k'.hom) ≫ k.inv ≫ biprod.snd, ?_, ?_⟩⟩
  · calc ((biprod.inr ≫ k.hom) ≫ k'.inv ≫ biprod.snd) ≫ (biprod.inr ≫ k'.hom) ≫ k.inv ≫ biprod.snd
        = ((biprod.inr ≫ k.hom) ≫ (k'.inv ≫ biprod.snd ≫ biprod.inr ≫ k'.hom)) ≫
            k.inv ≫ biprod.snd := by simp only [Category.assoc]
      _ = (biprod.inr ≫ k.hom) ≫ k.inv ≫ biprod.snd := by rw [hq', a]
      _ = 𝟙 _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc, biprod.inr_snd]
  · calc ((biprod.inr ≫ k'.hom) ≫ k.inv ≫ biprod.snd) ≫ (biprod.inr ≫ k.hom) ≫ k'.inv ≫ biprod.snd
        = ((biprod.inr ≫ k'.hom) ≫ (k.inv ≫ biprod.snd ≫ biprod.inr ≫ k.hom)) ≫
            k'.inv ≫ biprod.snd := by simp only [Category.assoc]
      _ = (biprod.inr ≫ k'.hom) ≫ k'.inv ≫ biprod.snd := by rw [hq, a']
      _ = 𝟙 _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc, biprod.inr_snd]

end HodgeAtoms.Stack
