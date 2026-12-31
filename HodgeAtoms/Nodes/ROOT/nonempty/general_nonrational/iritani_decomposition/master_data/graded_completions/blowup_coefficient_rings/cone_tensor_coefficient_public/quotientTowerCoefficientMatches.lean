module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.degreewiseCoefficientMatches
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTowerLimEquiv


@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings





/-- Coefficient matching for maps between limits of degreewise quotient towers. -/
def quotientTowerCoefficientMatches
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
    {C : Type*} (oldCoefficient : G w → C) (newCoefficient : H w → C) : Prop :=
  let eSrc := source.quotientTowerLimEquiv w
  let eTgt := target.quotientTowerLimEquiv w
  degreewiseCoefficientMatches
    ((eTgt.toLinearMap.comp f).comp eSrc.symm.toLinearMap)
    N oldCoefficient newCoefficient

end HodgeAtoms.BlowupCoefficientRings
