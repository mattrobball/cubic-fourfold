module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSectionPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentBaseChangeChartCompat.degreeDeltaBeta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
theorem degreeDeltaBetaCompositeFst {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W)) :
    (etaleCompositeSectionPair f g hX hY hZ V U W s t).1 = t.1 ≫ s.1 := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse representable comparison intertwines a section-pair
isomorphism with its left Kan extension. -/
theorem degreeDeltaBetaEpiTwoCell {X Z : StackInGroupoids.{u}}
    (g1 g2 : StackInGroupoids.Hom Z X)
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (β : sectionPairFunctor g1 hX hZ ≅ sectionPairFunctor g2 hX hZ)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (degreeDeltaBetaRepIso g2 hX hZ W).inv ≫
        (Functor.isoWhiskerLeft
          (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
          (uliftYoneda.{u + 1}.lan.mapIso β)).inv.app
          ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj W)) =
      β.inv.app W ≫ (degreeDeltaBetaRepIso g1 hX hZ W).inv := by
  rw [degreeDeltaBetaRepIso_inv_eq, degreeDeltaBetaRepIso_inv_eq,
    sectionPairsToEtaleInverseImage_eq, sectionPairsToEtaleInverseImage_eq]
  simp [Functor.lan, Presheaf.isExtensionAlongULiftYoneda, ← Functor.map_comp]

end HodgeAtoms.Stack
