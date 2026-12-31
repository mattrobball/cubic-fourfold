module

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.degreewiseCoefficientMatches
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.degreewiseCoefficientMatches
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- Matching supplies a source level and compares representatives in the two quotient towers. -/
theorem quotientTowerCoefficientMatches_level
    {R : Type*} [CommRing R]
    {P Q : Type*} [Ring P] [Ring Q] [Algebra R P] [Algebra R Q]
    {G : ℤ → Submodule R P} {H : ℤ → Submodule R Q}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {L : ∀ w : ℤ, ℕ → Submodule R (H w)}
    {J : ℕ → Ideal P} {I : ℕ → Ideal Q}
    {algG : ∀ a : R, algebraMap R P a ∈ G 0}
    {algH : ∀ a : R, algebraMap R Q a ∈ H 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    {mulH : ∀ u v (x : H u) (y : H v), (x : Q) * y ∈ H (u + v)}
    (source : QuotientComponentProductData G K J algG mulG)
    (target : QuotientComponentProductData H L I algH mulH)
    (w : ℤ) (f : (source.quotientTower w).lim →ₗ[R] (target.quotientTower w).lim) (N : ℕ)
    {C : Type*} (oldCoefficient : G w → C) (newCoefficient : H w → C)
    (h : quotientTowerCoefficientMatches source target w f N oldCoefficient newCoefficient) :
    ∃ L : ℕ, ∀ (x : (source.quotientTower w).lim) (a : G w) (b : H w),
      (source.quotientTowerLimEquiv w x).1 L = Submodule.Quotient.mk a →
      (target.quotientTowerLimEquiv w (f x)).1 N = Submodule.Quotient.mk b →
      newCoefficient b = oldCoefficient a := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun x a b ha hb => hL (source.quotientTowerLimEquiv w x) a b ha ?_⟩
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hb

/-- A source level comparing representatives in the two quotient towers gives coefficient
matching. -/
theorem quotientTowerCoefficientMatches_of_level
    {R : Type*} [CommRing R]
    {P Q : Type*} [Ring P] [Ring Q] [Algebra R P] [Algebra R Q]
    {G : ℤ → Submodule R P} {H : ℤ → Submodule R Q}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {L : ∀ w : ℤ, ℕ → Submodule R (H w)}
    {J : ℕ → Ideal P} {I : ℕ → Ideal Q}
    {algG : ∀ a : R, algebraMap R P a ∈ G 0}
    {algH : ∀ a : R, algebraMap R Q a ∈ H 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    {mulH : ∀ u v (x : H u) (y : H v), (x : Q) * y ∈ H (u + v)}
    (source : QuotientComponentProductData G K J algG mulG)
    (target : QuotientComponentProductData H L I algH mulH)
    (w : ℤ) (f : (source.quotientTower w).lim →ₗ[R] (target.quotientTower w).lim) (N : ℕ)
    {C : Type*} (oldCoefficient : G w → C) (newCoefficient : H w → C)
    (h : ∃ L : ℕ, ∀ (x : (source.quotientTower w).lim) (a : G w) (b : H w),
      (source.quotientTowerLimEquiv w x).1 L = Submodule.Quotient.mk a →
      (target.quotientTowerLimEquiv w (f x)).1 N = Submodule.Quotient.mk b →
      newCoefficient b = oldCoefficient a) :
    quotientTowerCoefficientMatches source target w f N oldCoefficient newCoefficient := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun y a b ha hb => hL ((source.quotientTowerLimEquiv w).symm y) a b ?_ ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply] using ha
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using hb

end HodgeAtoms.BlowupCoefficientRings
