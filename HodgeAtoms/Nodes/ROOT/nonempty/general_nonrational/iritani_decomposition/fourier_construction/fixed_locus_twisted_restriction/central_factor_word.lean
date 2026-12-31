module
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

-- The character generator uses Additive (characterGroup _), while the Euler factor uses Finsupp.
-- Rewriting the generator and scalar sum requires unfolding those equivalent carriers.
set_option backward.isDefEq.respectTransparency false in
/-- Extract the leading character monomials from an ordered Euler cap word. -/
theorem bigJFixed_central_factor_word (X : AffineEquivariantDMStack ℂ 1)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (z : Λˣ)
    (hz : (z : Λ) = algebraMap _ Λ (equivariantChowCharacterGenerator χ))
    {W : Finset ℤ} (hw : 0 ∉ W)
    (B : W → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (r : W → ℕ) (l : List W) :
    let v := fun a : W => algebraMap ℚ Λ (a.val : ℚ) * (z : Λ)
    let u := fun a : W => algebraMap ℚ Λ (a.val : ℚ)⁻¹ * (↑z⁻¹ : Λ)
    localizedEquivariantChowCap X
        (l.map fun a => characterWeightEulerFactor X (B a) (r a) (a.val • χ)).prod =
      (l.map fun a => v a ^ r a).prod • (l.map fun a =>
        ∑ i ∈ Finset.range (r a + 1), u a ^ i • localizedEquivariantChernCap X (B a) i).prod := by
  intro v u
  have factor (a : W) : localizedEquivariantChowCap X
      (characterWeightEulerFactor X (B a) (r a) (a.val • χ)) =
      v a ^ r a • ∑ i ∈ Finset.range (r a + 1), u a ^ i • localizedEquivariantChernCap X (B a) i := by
    have hn : (a.val : ℚ) ≠ 0 := by
      exact_mod_cast (show a.val ≠ 0 from fun e => hw (e ▸ a.property))
    have hu : v a * u a = 1 := by
      unfold v u
      rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hn, map_one, Units.mul_inv, one_mul]
    have hgen : equivariantChowCharacterGenerator (a.val • χ) =
        (a.val : ℚ) • equivariantChowCharacterGenerator χ := by
      rw [equivariantChowCharacterGenerator_eq, equivariantChowCharacterGenerator_eq, ← map_smul]
      simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have hp (n : ℕ) (y : LocalizedEquivariantChow X) :
        localizedEquivariantChowCap X ((equivariantChowCoefficientMap X
          (equivariantChowCharacterGenerator (a.val • χ))) ^ n) y = v a ^ n • y := by
      induction n generalizing y with
      | zero => simp [localizedEquivariantChowCap_one]
      | succ n ih =>
        rw [pow_succ, localizedEquivariantChowCap_mul, mul_apply_eq_comp,
          localizedEquivariantChowCap_coefficientMap, ih, smul_smul, pow_succ]
        simp [v,hz,hgen,Algebra.smul_def]
    unfold characterWeightEulerFactor
    apply LinearMap.ext
    intro y
    rw [localizedEquivariantChowCap_finset_sum, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : v a ^ r a * u a ^ i = v a ^ (r a - i) := by
      have h : i ≤ r a := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel h]
      rw [pow_add, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
    rw [LinearMap.smul_apply, smul_smul, he, localizedEquivariantChernCap_eq]
    rw [localizedEquivariantChowCap_mul, mul_apply_eq_comp, hp, map_smul]
    congr 3
    apply Subtype.ext
    exact equivariantChowHomogeneousOperation_coe _ _ _
  induction l with
  | nil =>
    apply LinearMap.ext
    intro y
    simp [localizedEquivariantChowCap_one]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, localizedEquivariantChowCap_mul, factor, ih,
      smul_mul_assoc, mul_smul_comm]
    apply LinearMap.ext
    intro y
    simp only [LinearMap.smul_apply, smul_smul]
    rw [mul_comm (List.prod _)]
end HodgeAtoms
