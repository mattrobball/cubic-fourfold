module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality
import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.ClosedCover
import StacksFrontier.AlgebraicGeometry.Chow.GysinFundamentalClass
import StacksFrontier.AlgebraicGeometry.Chow.IntersectionProductRegularImmersion

public section

open CategoryTheory AlgebraicGeometry Stacks.Chow Stacks.WeilCohomology
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "C₀" => fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ

private theorem bigJFixed_restricted_cap_rule {T Y : Scheme.{0}}
    (t : T ⟶ S) [LocallyOfFiniteType t] (s : Y ⟶ S) [LocallyOfFiniteType s]
    (u : T ⟶ Y) [LocallyOfFiniteType u] (hu : u ≫ s = t) (m c : ℤ)
    (α : chowCohomologyComponent C₀ G₀ s c) :
    chowCohomologyCapFundamentalClass C₀ G₀ t m c
      (chowCohomologyRestrictionOfEq C₀ t s hu G₀
        (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α) ≍
    α.idRule C₀ s G₀ u m (fundamentalChowClass C₀ (u ≫ s) m) := by
  subst t
  rw [← chowCohomologyCap_fundamentalChowClass, chowCohomologyCap_restrictionOfEq]
  rfl

/-- Intersecting a restricted operational class capped with the total fundamental
class with a principal Cartier fibre gives the restricted cap on the fibre. -/
theorem bigJFixed_principal_cap {T Y : Scheme.{0}}
    (t : T ⟶ S) [LocallyOfFiniteType t] (s : Y ⟶ S) [LocallyOfFiniteType s]
    (u : T ⟶ Y) [LocallyOfFiniteType u] (hu : u ≫ s = t) (m c k : ℤ)
    (hk : m - c = k) (α : chowCohomologyComponent C₀ G₀ s c)
    (g : Γ(T, ⊤)) (hdim : schemeDeltaDimension C₀ t ≤ ((m + 1 : ℤ) : EInt))
    (hreg : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.Divisors.zeroScheme T (Stacks.AlgebraicGeometry.Scheme.unitModule T) g)) :
    let L := Stacks.AlgebraicGeometry.Scheme.unitModule T
    let j := (Stacks.Divisors.zeroScheme T L g).subschemeι
    chowCohomologyCapFundamentalClass C₀ G₀ (j ≫ t) m c
      (chowCohomologyRestrictionOfEq C₀ (j ≫ t) s (show (j ≫ u) ≫ s = j ≫ t by rw [Category.assoc, hu])
        G₀ (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α) ≍
    gysinChowOfInvertible C₀ t k L g
      (chowGroupDegreeEquiv C₀ t (show m + 1 - c = k + 1 by omega)
        (chowCohomologyCapFundamentalClass C₀ G₀ t (m+1) c
          (chowCohomologyRestrictionOfEq C₀ t s hu G₀
            (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α))) := by
  subst t
  subst k
  intro L j
  have e := BivariantClass.idRule_gysin C₀ s α u L g m
    (fundamentalChowClass C₀ (u ≫ s) (m+1))
  have eg := gysinChowOfInvertible_fundamentalChowClass C₀ (u ≫ s) m L g hdim hreg
  change (gysinSystemOfInvertible C₀).onChow (u ≫ s) L g m _ = _ at eg
  rw [eg] at e
  refine (bigJFixed_restricted_cap_rule _ s (j ≫ u) (Category.assoc _ _ _) m c α).trans ?_
  refine (heq_of_eq e).trans (heq_of_eq ?_)
  apply congrArg (gysinChowOfInvertible C₀ (u ≫ s) (m-c) L g)
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  exact (bigJFixed_restricted_cap_rule _ s u rfl (m+1) c α).symm.trans
    (chowGroupDegreeEquiv_heq C₀ _ _ _).symm

end HodgeAtoms
