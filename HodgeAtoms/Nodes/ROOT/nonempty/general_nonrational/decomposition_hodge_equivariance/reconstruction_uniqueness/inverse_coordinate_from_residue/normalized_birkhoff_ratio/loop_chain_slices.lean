module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_chain_rule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public noncomputable section

namespace HodgeAtoms

open TauCeti
open scoped BigOperators

set_option autoImplicit false
set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

local notation "𝒮ℂ(" p "," e ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) _ e

/-- The scalar chain rule gives the loop equation on each Laurent polynomial
coefficient if the chosen operators respect coefficient extraction. -/
@[blueprint "HodgeAtoms.loopEuler_chain_of_slices"]
theorem loopEuler_chain_of_slices
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d) (hf : ∀ c : ℝ, {d | e d < c}.Finite)
    (F : K → 𝒮ℂ(p,e)) (h0 : ∀ i, ((F i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((F i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (s : 𝒮(p,e,A∞) →+* 𝒮(p,e,A∞))
    (hs : ∀ x, IsLoopBulkSubstitution p e F x (s x))
    (L : ((D × (K →₀ ℕ)) →+ ℂ) → 𝒮(p,e,A∞) →+ 𝒮(p,e,A∞))
    (U : K → 𝒮(p,e,A∞) →+ 𝒮(p,e,A∞)) (V : K → 𝒮(p,e,A∞))
    (z : ℤ)
    (hL : ∀ w x, loopCoeffHom p e z (L w x) =
      eulerWeightOp p e (HahnSeries.C : ℂ →+* LaurentSeries ℂ) w (loopCoeffHom p e z x))
    (hU : ∀ a x d, (loopCoeffHom p e z (U a x)).coeff d =
      SuperMvPowerSeries.pderiv p (AlgHom.id _ _) a ((loopCoeffHom p e z x).coeff d))
    (hV : ∀ a x, loopCoeffHom p e z (x * V a) =
      loopCoeffHom p e z x * eulerWeightOp p e (HahnSeries.C : ℂ →+* LaurentSeries ℂ) (eulerWeightHom (K := K) e) (F a))
    (x : 𝒮(p,e,A∞)) :
    loopCoeffHom p e z (L (eulerWeightHom (K := K) e) (s x)) =
      loopCoeffHom p e z (s (L (eulerEnergyHom (K := K) e) x) + ∑ a, s (U a x) * V a) := by
  have h2 : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
    HahnSeries.ext (funext fun k => by
      have h := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
      exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h))
  obtain ⟨hr, hq⟩ := novikovSuper_relations_of_parity hp hf h2 hpar
  obtain ⟨σ, hσ, -⟩ := novikovSuperSubstitution_ringHom hp hf F h0 hr hq
  have sub (y : 𝒮(p,e,A∞)) : NovikovSuperSubstitution p e F
      (loopCoeffHom p e z y) (loopCoeffHom p e z (s y)) := by
    rw [← (isLoopBulkSubstitution_iff_loopCoeffHom p e F σ hσ y (s y)).mp (hs y) z]
    exact hσ _
  rw [map_add, map_sum]
  rw [Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hV a (s (U a x)))]
  refine novikovSuperSubstitution_eulerDerivative p e hp hf F h0 hpar
    _ _ (loopCoeffHom p e z (L (eulerEnergyHom (K := K) e) x)) _ _
    (fun a => loopCoeffHom p e z (U a x)) (fun a => loopCoeffHom p e z (s (U a x)))
    (fun a => eulerWeightOp p e (HahnSeries.C : ℂ →+* LaurentSeries ℂ) (eulerWeightHom (K := K) e) (F a))
    (sub x) ?_ (sub _) (fun a => hU a x) (fun a => sub _) ?_ ?_
  · intro d m
    rw [hL, eulerWeightOp_coeff, HahnSeries.C_mul_eq_smul]
    rw [eulerEnergyHom_apply]
  · intro d m
    rw [hL, eulerWeightOp_coeff, HahnSeries.C_mul_eq_smul]
    rw [eulerWeightHom_apply]
  · intro a d m
    rw [eulerWeightOp_coeff, HahnSeries.C_mul_eq_smul]
    rw [eulerWeightHom_apply]

end HodgeAtoms
