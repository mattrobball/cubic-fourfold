module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSectionPair

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The map from section pairs to the inverse image of a sheafified representable is
natural in the represented chart. -/
@[blueprint "qc_section_pairs_inverse_image_natural"]
theorem sectionPairsToEtaleInverseImage_natural {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (v : V ⟶ V') :
    (sectionPairFunctor g hX hY).map v ≫ sectionPairsToEtaleInverseImage hX hY g V' =
      sectionPairsToEtaleInverseImage hX hY g V ≫
        (inducedEtaleRingedToposMorphism g hX hY).geometric.L.map
          ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
            (yoneda.map v)) := by
  rw [sectionPairsToEtaleInverseImage_eq, sectionPairsToEtaleInverseImage_eq]
  let P := sectionPairFunctor g hX hY
  let L := uliftYoneda.{u + 1}.leftKanExtension P
  let α := (Presheaf.isExtensionAlongULiftYoneda.{u + 1} P).inv
  have h1 : P.map v ≫ α.app V' = α.app V ≫ L.map (uliftYoneda.map v) := α.naturality v
  have h2 : uliftYoneda.map v ≫ (uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V' =
      (uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V ≫ yoneda.map v :=
    (uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.naturality v
  have h3 := (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
    (Type (u + 1))).unit.naturality (yoneda.map v)
  change P.map v ≫ α.app V' ≫ L.map ((uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V') ≫
      L.map ((sheafificationAdjunction _ (Type (u + 1))).unit.app (yoneda.obj V')) =
    (α.app V ≫ L.map ((uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V) ≫
      L.map ((sheafificationAdjunction _ (Type (u + 1))).unit.app (yoneda.obj V))) ≫
      L.map ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
        (yoneda.map v)).hom
  rw [reassoc_of% h1, Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp,
    ← L.map_comp, ← L.map_comp]
  refine congrArg (fun t => α.app V ≫ L.map t) ?_
  rw [reassoc_of% h2]
  exact congrArg (fun t => (uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V ≫ t) h3

local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
/-- An arrow of the total étale site over a face is represented by a section pair. -/
@[blueprint "qc_face_arrow_section_pair"]
theorem faceArrow_sectionPair {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj k)).toSchPseudofunctor)
    (a : (SimplicialSpaceEtaleSite.degreeInclusion D k).obj U ⟶
      (SimplicialSpaceEtaleSite.degreeInclusion D n).obj V)
    (ha : a.hom.right = φ) :
    ∃ q : ((sectionPairFunctor (SpaceMap (D.map φ))
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k))).obj V).obj.obj (op U),
      a.hom.left = q.1 := by
  have hw : a.hom.left ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V).obj.hom =
      ((SimplicialSpaceEtaleSite.degreeInclusion D k).obj U).obj.hom ≫ D.map φ := by
    rw [← ha]
    exact a.hom.w
  exact ⟨⟨a.hom.left,
    mkSectionPairIso ((Functor.const SemiSimplexCategoryᵒᵖ).map (D.map φ)) n V U
      (algebraicSpaceEtaleObject_v_eq_degreeInclusion (D := D) n V)
      (algebraicSpaceEtaleObject_v_eq_degreeInclusion (D := D) k U) a.hom.left hw⟩, rfl⟩

end HodgeAtoms.Stack
