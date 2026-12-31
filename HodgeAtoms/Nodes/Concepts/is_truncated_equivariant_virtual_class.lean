module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class

/-!
# The equivariant virtual class of a truncated obstruction arrow
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "hPt(" k ")" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack

/-- An equivariant Chow class of degree `v` is a virtual class of a truncated obstruction arrow if the
arrow descends to a compatible family of theories of virtual dimension `v` on the mixed spaces of all
good pairs which are stable in some degree `i ≤ v`, and the value of the class at each of these pairs is
the virtual class of the theory there. -/
@[blueprint "is_truncated_equivariant_virtual_class"]
def IsTruncatedEquivariantVirtualClass {k : Type} [Field k] {r : ℕ} (Z : AffineEquivariantDMStack k r)
    (act : DmStackGroupAction (G := Tor(k, r).X) Z.toStackOver.X Z.toStackOver.toBase)
    (C : RelativeDmCotangentPresentation Z.toStackOver.toBase)
    {K : DerivedCategory (DifferentialStackModules Z.toStackOver.X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Z.isDM.1 hPt(k)))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) Tor(k, r).X Z.isDM.1 act K
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1)
      (smallEtaleHasDerivedCategory _))
    (v : ℤ) (z : EquivariantChowGroup Z v) : Prop :=
  ∃ (r₁ r₀ : ℕ) (hv : v = 0 + (r₀ : ℤ) - r₁) (i : ℤ) (hi : i ≤ v)
    (A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces
      (stackActionQuotientForget Tor(k, r) Z.stack Z.action)) (Z.comparisons i) 0 r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses A),
    IsTruncatedMixedObstructionDescent Z act C φ desc A ∧
    ∀ a : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension,
      z.val ⟨a.codim, lt_of_le_of_lt (sub_le_sub_left hi _) a.stableRange, a.pair, a.classifying,
          a.classifies⟩ =
        rationalChowReindex (X := (a.mixed (stackActionQuotientForget Tor(k, r) Z.stack Z.action)).X)
          (show (0 + (a.pair.dimension : ℤ) - r) + (r₀ : ℤ) - r₁ = v + a.pair.dimension - r by omega)
          (behrendFantechiVirtualClass ((Z.comparisons i).mixedDM a) (A.stageBase a)
            (A.diagram.stage a) (A.stage a) (H.stage a))

end HodgeAtoms
