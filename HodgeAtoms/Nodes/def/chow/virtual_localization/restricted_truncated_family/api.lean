module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family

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
  (Z : AffineEquivariantDMStack k r)
  (a : Z.action.action ⟶ X.action.action) {r₁ r₀ : ℕ} {j : ℤ}
  (A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces
    (stackActionQuotientForget (Tor k r) Z.stack Z.action)) (Z.comparisons j) 0 r₁ r₀)

/-- The defining property of a family given by the restriction of a truncated obstruction theory. -/
theorem isRestrictedTruncatedFamily_iff :
    IsRestrictedTruncatedFamily X G ρ action C φ desc Z a A ↔
  let T := Tor k r
  let hS := (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
  let i := coherentActionUnderlyingMap T Z.stack Z.action X.stack X.action a
  ∃ (az : DmStackGroupAction (G := T.X) Z.toStackOver.X Z.toStackOver.toBase)
        (_ : DmActionRealizesCoherentAction (X := Z.stack) az Z.action)
        (CZ : RelativeDmCotangentPresentation Z.toStackOver.toBase)
        (cell : (i.left ≫ X.toStackOver.toBase : Z.toStackOver.X.toSchPseudofunctor ⟶
            (Base k).X.toSchPseudofunctor) ≅ Z.toStackOver.toBase ≫ 𝟙 _),
        let hP := groupSchemeActionProduct_isDeligneMumford T Z.toStackOver Z.isDM.1
        let hQ := groupSchemeActionTriple_isDeligneMumford T Z.toStackOver Z.isDM.1
        let hGX := groupSchemeActionProduct_isDeligneMumford G X.toStackOver X.isDM.1
        let L := (dmStackDerivedPullback i.left X.isDM.1 Z.isDM.1).obj K
        ∃ (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) T.X Z.isDM.1 az L
            hP (smallEtaleHasDerivedCategory _) hQ (smallEtaleHasDerivedCategory _)),
          IsRestrictedActionGroupoidIso i.left (schemeStackMap ρ.hom.hom.left)
            (actFst (G := G.X) X.toStackOver.toBase) (actFst (G := T.X) Z.toStackOver.toBase)
            (groupSchemeActionProjectionPseudofunctor G.X X.toStackOver) action.smul
            (groupSchemeActionProjectionPseudofunctor T.X Z.toStackOver) az.smul
            X.isDM.1 Z.isDM.1 hGX hP K desc.descentIso d.descentIso ∧
          let cot := (RelativeDmCotangentDescent X.isDM.1 Z.isDM.1 hS hS X.toStackOver.toBase
            Z.toStackOver.toBase i.left (𝟙 (Base k).X.toSchPseudofunctor) cell C CZ).val
          let ψ := dmTruncatedPullback i.left X.isDM.1 Z.isDM.1 φ ≫
            (DerivedCategory.TStructure.t.truncGE (-1)).map cot
          IsTruncatedMixedObstructionDescent Z az CZ ψ d A := by
  delta IsRestrictedTruncatedFamily
  -- Compare the propositions directly after unfolding only the defining predicate.
  set_option backward.isDefEq.respectTransparency true in
    with_unfolding_none
      apply Iff.of_eq
      apply_rfl

end HodgeAtoms
