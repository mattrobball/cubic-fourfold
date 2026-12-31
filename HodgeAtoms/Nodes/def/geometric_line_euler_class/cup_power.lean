module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power

public section

namespace HodgeAtoms

/-- Reversing the sign of a degree-two class contributes one minus sign per cup factor.
In particular this converts raw line Euler powers to geometrically normalized powers. -/
@[blueprint "HodgeAtoms.singularCohomologyCupPower_neg"]
theorem singularCohomologyCupPower_neg (X : TopCat.{u}) {K : Type u} [Field K]
    (p : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2) (l : ℕ) :
    (singularCohomologyCupPower X (-p)).val l =
      (-1 : K) ^ l • (singularCohomologyCupPower X p).val l := by
  induction l with
  | zero =>
    rw [pow_zero, one_smul, (singularCohomologyCupPower X (-p)).property.1,
      (singularCohomologyCupPower X p).property.1]
  | succ l ih =>
    rw [(singularCohomologyCupPower X (-p)).property.2.1 l,
      (singularCohomologyCupPower X p).property.2.1 l, ih,
      map_smul, LinearMap.smul_apply, map_neg, pow_succ, mul_smul, neg_one_smul]

end HodgeAtoms
