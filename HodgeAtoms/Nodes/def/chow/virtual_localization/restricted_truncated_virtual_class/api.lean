module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_virtual_class
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_virtual_class

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))


local notation "Tor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

variable {k : Type} [Field k] {r : ℕ} (X : AffineEquivariantDMStack k r)
  (G : Grp (Over (Spec (CommRingCat.of k)))) (ρ : Tor k r ⟶ G)
  (action : DmStackGroupAction (G := G.X) X.toStackOver.X X.toStackOver.toBase)
  (C : RelativeDmCotangentPresentation X.toStackOver.toBase)
  {K : DerivedCategory (DifferentialStackModules X.toStackOver.X)}
  (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject X.isDM.1
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack))
  (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) G.X X.isDM.1 action K
    (groupSchemeActionProduct_isDeligneMumford G X.toStackOver X.isDM.1) (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford G X.toStackOver X.isDM.1) (smallEtaleHasDerivedCategory _))
  (Z : AffineEquivariantDMStack k r) (a : Z.action.action ⟶ X.action.action) (v : ℤ)
  (z : EquivariantChowGroup Z v)

/-- The defining property of the virtual class of a restricted truncated obstruction theory. -/
theorem isRestrictedTruncatedVirtualClass_iff :
    IsRestrictedTruncatedVirtualClass X G ρ action C φ desc Z a v z ↔
  ∃ (r₁ r₀ : ℕ) (j : ℤ) (A : EdidinGrahamCompatibleObstructionTheories
      (absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget (Tor k r) Z.stack Z.action))
      (Z.comparisons j) 0 r₁ r₀) (H : EdidinGrahamVirtualConeHypotheses A),
    j ≤ v ∧ v = (r₀ : ℤ) - r₁ ∧ IsRestrictedTruncatedFamily X G ρ action C φ desc Z a A ∧
    ∀ (b : EdidinGrahamStablePair (K := k) r j Z.toStackOver.chowDimension)
      (hb : Z.toStackOver.chowDimension - v < (b.codim : ℤ))
      (h : 0 + (b.pair.dimension : ℤ) - r + r₀ - r₁ = v + b.pair.dimension - r),
      z.val ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ =
        rationalChowReindex (X := (b.mixed (stackActionQuotientForget (Tor k r) Z.stack
          Z.action)).X) h (behrendFantechiVirtualClass ((Z.comparisons j).mixedDM b)
            (A.stageBase b) (A.diagram.stage b) (A.stage b) (H.stage b)) := by
  delta IsRestrictedTruncatedVirtualClass
  -- Compare the propositions directly after unfolding only the defining predicate.
  set_option backward.isDefEq.respectTransparency true in
    with_unfolding_none
      apply Iff.of_eq
      apply_rfl

end HodgeAtoms
