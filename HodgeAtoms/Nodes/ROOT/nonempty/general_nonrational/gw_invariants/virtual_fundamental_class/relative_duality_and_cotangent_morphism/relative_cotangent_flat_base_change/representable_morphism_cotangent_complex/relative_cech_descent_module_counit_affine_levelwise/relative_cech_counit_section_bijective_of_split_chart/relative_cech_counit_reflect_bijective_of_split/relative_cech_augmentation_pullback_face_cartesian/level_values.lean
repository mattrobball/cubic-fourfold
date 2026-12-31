module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.face_map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.pasted_iso_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_module_face_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open SimplicialSpaceEtaleSite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj _ ⟶
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj _)

/-- Cartesianness along a face follows from the values, at section pairs, of level
identifications of the pullbacks of a module on a Deligne-Mumford stack. -/
theorem faceCartesian_of_level_values {D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (N : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (αn : (ofAlgSpace (D.obj n)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (αk : (ofAlgSpace (D.obj k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (γ : (SpaceMap (D.map φ) ≫ αn) ≅ αk)
    (An : (modulePullback _ _ (inducedEtaleRingedToposMorphism (X := X) (X' := ofAlgSpace (D.obj n)) αn hX
      (algebraicSpace_isDeligneMumford (D.obj n)))).obj M ≅ (degreeModuleRestriction D n).obj N)
    (Ak : (modulePullback _ _ (inducedEtaleRingedToposMorphism (X := X) (X' := ofAlgSpace (D.obj k)) αk hX
      (algebraicSpace_isDeligneMumford (D.obj k)))).obj M ≅ (degreeModuleRestriction D k).obj N)
    (H : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj k)).toSchPseudofunctor)
      (p : ((inducedEtaleRingedToposMorphism (X := X) (X' := ofAlgSpace (D.obj n)) αn hX
          (algebraicSpace_isDeligneMumford (D.obj n))).geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op W))
      (q : (sectionPairPresheaf (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k))
        (SpaceMap (D.map φ)) W (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k))).obj (op U))
      (F : (degreeInclusion D k).obj U ⟶ (degreeInclusion D n).obj W)
      (_ : F.hom.right = φ) (_ : F.hom.left = q.1),
      ∃ (s : (sectionPairPresheaf (X := X) (X' := ofAlgSpace (D.obj n)) αn V hX
            (algebraicSpace_isDeligneMumford (D.obj n))).obj (op W))
        (t : (sectionPairPresheaf (X := X) (X' := ofAlgSpace (D.obj k)) αk V hX
            (algebraicSpace_isDeligneMumford (D.obj k))).obj (op U)),
        (sectionPairsToEtaleInverseImage (X := X) (X' := ofAlgSpace (D.obj n)) hX (algebraicSpace_isDeligneMumford (D.obj n)) αn V).hom.app
          (op W) s = p ∧
        etaleCompositeSectionPair (Y := ofAlgSpace (D.obj n)) (Z := ofAlgSpace (D.obj k))
            αn (SpaceMap (D.map φ)) hX (algebraicSpace_isDeligneMumford (D.obj n))
            (algebraicSpace_isDeligneMumford (D.obj k)) V W U s q =
          ⟨t.1, t.2 ≪≫ Bicategory.whiskerLeftIso U.v γ.symm⟩ ∧
        ∀ m : M.val.obj (op V), ∃ x : N.val.obj (op ((degreeInclusion D n).obj W)),
          (An.hom.val.app (op W)).hom
              (modulePullbackPointValue (inducedEtaleRingedToposMorphism (X := X) (X' := ofAlgSpace (D.obj n)) αn hX
                (algebraicSpace_isDeligneMumford (D.obj n))) M
                ((sectionPairsToEtaleInverseImage (X := X) (X' := ofAlgSpace (D.obj n)) hX
                  (algebraicSpace_isDeligneMumford (D.obj n)) αn V).hom.app (op W) s) m) =
            (((eqToIso (degreeModuleRestriction_eq D n)).app N).inv.val.app (op W)).hom x ∧
          (Ak.hom.val.app (op U)).hom
              (modulePullbackPointValue (inducedEtaleRingedToposMorphism (X := X) (X' := ofAlgSpace (D.obj k)) αk hX
                (algebraicSpace_isDeligneMumford (D.obj k))) M
                ((sectionPairsToEtaleInverseImage (X := X) (X' := ofAlgSpace (D.obj k)) hX
                  (algebraicSpace_isDeligneMumford (D.obj k)) αk V).hom.app (op U) t) m) =
            (((eqToIso (degreeModuleRestriction_eq D k)).app N).inv.val.app (op U)).hom
              (N.val.map F.op x)) :
    simplicialFaceCartesian φ N := by
  obtain ⟨τ, hiff, hval⟩ := exists_faceMap_value (D := D) φ N
  refine hiff.2 ?_
  obtain ⟨ar, har, -, -⟩ := simplicialFaceArrows (D := D) φ
  refine isIso_of_pastedPair_values (Y := ofAlgSpace (D.obj n)) (Z := ofAlgSpace (D.obj k))
    αn (SpaceMap (D.map φ)) hX (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k)) M γ
    ((degreeModuleRestriction D n).obj N) ((degreeModuleRestriction D k).obj N) An Ak τ
    (fun W => relativeCechSquareAugmentation_sectionPairs_isIso _ _ _ W)
    fun V W U p q => ?_
  obtain ⟨s, t, hs, hst, hv⟩ := H V W U p q (ar W U q) (har W U q).1 (har W U q).2
  refine ⟨s, t, hs, hst, fun m => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hv m
  exact ((congrArg (fun z => (τ.val.app (op U)).hom (modulePullbackPointValue (inducedEtaleRingedToposMorphism (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k)) (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k)))
      ((degreeModuleRestriction D n).obj N) ((sectionPairsToEtaleInverseImage (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k)) (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q) z)) hx).trans
    (hval W U (ar W U q) (har W U q).1 q (har W U q).2 x)).trans hx'.symm

end HodgeAtoms.Stack
