module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Valuation.Discrete.Order

@[expose] public noncomputable section

open scoped WithZero

namespace HodgeAtoms

/-- The branch function in Kresch's two-divisor boundary with the orientation
D·[E] − E·[D]: with `s = x` the first defining function, `t = y` the second,
and `v = ord_V` along the branch `V`, this is `y ^ ord x / x ^ ord y` as in
Definition 1.6 (1), Proposition 1.9 (4), and Corollary 1.10. -/
@[blueprint "kresch_divisor_intersection_residue"]
def kreschDivisorIntersectionResidue {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    (s t : Kˣ) : (IsLocalRing.ResidueField v.valuationSubring)ˣ :=
  v.valuationSubring.unitGroupToResidueFieldUnits
    ⟨t ^ v.ord (s : K) / s ^ v.ord (t : K), by
      apply (v.mem_unitGroup_iff_ord_eq_zero _).2
      simp only [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
      rw [v.ord_div (zpow_ne_zero _ t.ne_zero) (zpow_ne_zero _ s.ne_zero),
        v.ord_zpow, v.ord_zpow]
      ring⟩

end HodgeAtoms
