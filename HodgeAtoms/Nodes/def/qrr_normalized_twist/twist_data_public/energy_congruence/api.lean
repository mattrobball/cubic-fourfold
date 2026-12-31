module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum BigOperators

namespace HodgeAtoms

open QRR

variable (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
  (V V' : W → FiniteLocallyFreeSheaf F.scheme)

/-- The twist class `c(V)^ε` depends only on the positive Chern character classes of the
weight parts: if `ch_l(V_α) = ch_l(V'_α)` for every weight `α` and every `l ≥ 1`, then
`c(V)^ε = c(V')^ε`. (The `l = 0` classes may differ: the `k = 0` parameter is zero.) -/
theorem twistCohomologyClass_eq_of_chernCharacter_eq
    (h : ∀ (α : W) (l : ℕ), l ≠ 0 →
      bundleChernCharacter F (V α) l = bundleChernCharacter F (V' α) l) (ε : ℤ) :
    twistCohomologyClass F hW V ε = twistCohomologyClass F hW V' ε := by
  have hexp : twistExponent F V = twistExponent F V' := by
    simp only [twistExponent]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    by_cases hk0 : k = 0
    · simp [hk0, twistParameter]
    · apply Finset.sum_congr rfl
      intro α _
      have hα0 : ((α : ℤ)) ≠ 0 := fun hh => hW (hh ▸ α.2)
      simp only [hα0, ite_false, weightChernCharacter]
      rw [h α k hk0]
  simp only [twistCohomologyClass, hexp]

/-- If all the positive Chern character classes of the weight parts of `V` vanish, then the
twist class `c(V)` is `1`. -/
theorem twistCohomologyClass_eq_one_of_chernCharacter_eq_zero
    (h : ∀ (α : W) (l : ℕ), l ≠ 0 → bundleChernCharacter F (V α) l = 0) :
    twistCohomologyClass F hW V 1 = 1 := by
  have hexp : twistExponent F V = 0 := by
    simp only [twistExponent]
    apply Finset.sum_eq_zero
    intro k _
    have hinner : (∑ α : W, if ((α : ℤ)) = 0 then 0 else
        twistParameter (α : ℤ) k • weightChernCharacter F V α k) = 0 := by
      by_cases hk0 : k = 0
      · simp [hk0, twistParameter]
      · apply Finset.sum_eq_zero
        intro α _
        have hα0 : ((α : ℤ)) ≠ 0 := fun hh => hW (hh ▸ α.2)
        simp only [hα0, ite_false, weightChernCharacter]
        rw [h α k hk0, smul_zero]
    rw [hinner, map_zero]
  simp only [twistCohomologyClass, hexp, one_smul, IsNilpotent.exp_zero]

/-- The twisted pairing depends on the twist bundle only through the twist class `c(V)`. -/
theorem twistedPairing_eq_of_twistCohomologyClass_eq
    (h : twistCohomologyClass F hW V 1 = twistCohomologyClass F hW V' 1) :
    twistedPairing F hW V = twistedPairing F hW V' := by
  funext a b
  simp only [twistedPairing, h]

end HodgeAtoms
