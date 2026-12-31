module

public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
import all HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_truncated_equivariant_virtual_class
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum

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
  (x : (equivariantChowTotalModule X : Type _))

/-- The total virtual class is characterized by the sum of the proper pushforwards of the marked virtual classes of all connected components. -/
theorem componentwiseTruncatedVirtualClass_iff : ComponentwiseTruncatedVirtualClass X G ρ action C φ desc x ↔
  let T := Tor k r
  let hS := (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
  ∃ (I : Finset (ConnectedComponents (StackPoints X.toStackOver.X)))
    (y : ConnectedComponents (StackPoints X.toStackOver.X) → (equivariantChowTotalModule X : Type _)),
    (∀ c, c ∈ I) ∧ x = ∑ c ∈ I, y c ∧ ∀ c,
    ∃ (Z : AffineEquivariantDMStack k r) (a : Z.action.action ⟶ X.action.action),
      let i := coherentActionUnderlyingMap T Z.stack Z.action X.stack X.action a
      IsStackConnectedComponentInclusion i.left c ∧
      ∃ (proper : IsProperMorphismDMStacks Z.isDM X.isDM i)
        (az : DmStackGroupAction (G := T.X) Z.toStackOver.X Z.toStackOver.toBase)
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
          ∃ (v : ℤ) (z : EquivariantChowGroup Z v),
            IsTruncatedEquivariantVirtualClass Z az CZ ψ d v z ∧
            y c = DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) v
              (equivariantChowPushforward Z X a proper v z) := Iff.rfl

end HodgeAtoms
