module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open SimplicialSpaceEtaleSite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

section General

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}

/-- A map out of a module pullback takes a pulled back section to the value prescribed by its
adjoint mate, transported along an isomorphism of the target. -/
private theorem app_pointValue_of_mate (f : RingedToposMorphism R S)
    (Mn : SheafOfModules.{u + 1} (ringCatSheaf R))
    (Mk Nk : SheafOfModules.{u + 1} (ringCatSheaf S))
    (t : (modulePullback R S f).obj Mn ⟶ Mk) (e : Mk ≅ Nk) {V : C} {U : D}
    (p : (f.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (y : Mn.val.obj (op V)) (z : Nk.val.obj (op U))
    (h : (e.hom.val.app (op U)).hom (evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Mk)
      f.geometric p ((modulePullbackMateOnTypes f Mn Mk t).hom.app (op V) y)) = z) :
    (t.val.app (op U)).hom (modulePullbackPointValue f Mn p y) = (e.inv.val.app (op U)).hom z := by
  have hinv := congrArg (fun a => (a.val.app (op U)).hom
    ((t.val.app (op U)).hom (modulePullbackPointValue f Mn p y))) e.hom_inv_id
  refine hinv.symm.trans (congrArg (fun w => (e.inv.val.app (op U)).hom w) ?_)
  exact (congrArg (fun w => (e.hom.val.app (op U)).hom w)
    (modulePullbackPointValue_app f Mn Mk t p y)).trans h

end General

/-- Naming the component of a natural transformation out of a composite at one object. -/
private theorem exists_component_iff {A B C : Type*} [Category A] [Category B] [Category C]
    {R : A ⥤ B} {G : B ⥤ C} {K : A ⥤ C} (τ : R ⋙ G ⟶ K) (N : A) (P : Prop)
    (hP : P ↔ IsIso (τ.app N)) :
    ∃ t : G.obj (R.obj N) ⟶ K.obj N, t = τ.app N ∧ (P ↔ IsIso t) :=
  ⟨τ.app N, rfl, hP⟩

local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj _ ⟶
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj _)

/-- A face of a simplicial algebraic space gives a map between the degree restrictions of a
module whose invertibility is cartesianness, with its value at section pairs. -/
theorem exists_faceMap_value {D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) :
    ∃ τ : (modulePullback _ _ (inducedEtaleRingedToposMorphism (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k)) (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k)))).obj ((degreeModuleRestriction D n).obj N) ⟶
        (degreeModuleRestriction D k).obj N,
      (simplicialFaceCartesian φ N ↔ IsIso τ) ∧
      ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj k)).toSchPseudofunctor)
        (F : (degreeInclusion D k).obj U ⟶ (degreeInclusion D n).obj W) (_ : F.hom.right = φ)
        (q : (sectionPairPresheaf (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k))
          (SpaceMap (D.map φ)) W (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k))).obj (op U)) (_ : F.hom.left = q.1)
        (x : N.val.obj (op ((degreeInclusion D n).obj W))),
        (τ.val.app (op U)).hom (modulePullbackPointValue (inducedEtaleRingedToposMorphism (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k)) (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k)))
            ((degreeModuleRestriction D n).obj N) ((sectionPairsToEtaleInverseImage (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k)) (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q)
            ((((eqToIso (degreeModuleRestriction_eq D n)).app N).inv.val.app (op W)).hom x)) =
          (((eqToIso (degreeModuleRestriction_eq D k)).app N).inv.val.app (op U)).hom
            (N.val.map F.op x) := by
  obtain ⟨τ, htau, hiff⟩ := faceMap_isIso_iff_simplicialFaceCartesian (D := D) φ
  obtain ⟨t, ht, hP⟩ := exists_component_iff τ N _ (hiff N)
  refine ⟨t, hP, fun W U F hF q hq x => ?_⟩
  have h4 := htau N W U F hF q hq x
  rw [← ht] at h4
  exact app_pointValue_of_mate (inducedEtaleRingedToposMorphism (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k))
      (SpaceMap (D.map φ)) (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)))
    ((degreeModuleRestriction D n).obj N) ((degreeModuleRestriction D k).obj N)
    _ t
    ((eqToIso (degreeModuleRestriction_eq D k)).app N)
    ((sectionPairsToEtaleInverseImage (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k))
      (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k))
      (SpaceMap (D.map φ)) W).hom.app (op U) q)
    ((((eqToIso (degreeModuleRestriction_eq D n)).app N).inv.val.app (op W)).hom x)
    (N.val.map F.op x) h4

end HodgeAtoms.Stack
