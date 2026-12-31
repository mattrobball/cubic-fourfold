module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.Algebra.Homology.DerivedCategory.FaithfulConservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_derived_isIso_of_etale_surjective_scheme_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_isIso_of_slices_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_total_left_pullback_on_cochains
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.def.stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_inverse_image_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Sheaf
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
set_option quotPrecheck false in
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

universe uA uB uC vA vB vC wA wB wC

/-- If a left derived functor `L` for `P` sends `u` to an isomorphism, where
`P ≅ F ⋙ G` for an exact `F` and an equivalence `G`, then the derived functor
of `F` sends `u` to an isomorphism. -/
private theorem isIso_mapDerivedCategory_of_equiv_comp
    {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
    {F : A ⥤ B} [F.Additive] [Limits.PreservesFiniteLimits F]
      [Limits.PreservesFiniteColimits F]
    (E : B ≌ C) [E.functor.Additive] [Limits.PreservesFiniteLimits E.functor]
      [Limits.PreservesFiniteColimits E.functor]
    {P : A ⥤ C} [P.Additive] (e : P ≅ F ⋙ E.functor)
    {L : DerivedCategory A ⥤ DerivedCategory C}
    {α : DerivedCategory.Q ⋙ L ⟶
      P.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    (hL : L.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)))
    {X Y : DerivedCategory A} (u : X ⟶ Y)
    (hu : IsIso (L.map u)) :
    IsIso (F.mapDerivedCategory.map u) := by
  have ecomp : DerivedCategory.Q ⋙
        (F.mapDerivedCategory ⋙ E.functor.mapDerivedCategory) ≅
      P.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors E.functor.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E.functor.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e.symm (ComplexShape.up ℤ))
        DerivedCategory.Q
  haveI : (F.mapDerivedCategory ⋙ E.functor.mapDerivedCategory).IsLeftDerivedFunctor
      ecomp.hom (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) _ ecomp
  haveI := hL
  have φ : L ≅ F.mapDerivedCategory ⋙ E.functor.mapDerivedCategory :=
    Functor.leftDerivedUnique (F.mapDerivedCategory ⋙ E.functor.mapDerivedCategory) L
      α ecomp.hom (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  have hcomp : IsIso ((F.mapDerivedCategory ⋙ E.functor.mapDerivedCategory).map u) :=
    (NatIso.isIso_map_iff φ u).mp hu
  have hIsoG : IsIso (E.functor.mapDerivedCategory.map (F.mapDerivedCategory.map u)) :=
    hcomp
  have hGG : E.functor.mapDerivedCategory ⋙ E.inverse.mapDerivedCategory ≅
      𝟭 (DerivedCategory B) :=
    Functor.mapDerivedCategoryCompIso E.functor E.inverse ≪≫
      CategoryTheory.Localization.liftNatIso DerivedCategory.Q
        (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
        ((E.functor ⋙ E.inverse).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q)
        ((𝟭 B).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
        (E.functor ⋙ E.inverse).mapDerivedCategory (𝟭 B).mapDerivedCategory
        (Functor.isoWhiskerRight
          (Functor.mapHomologicalComplexCompIso (Iso.refl (E.functor ⋙ E.inverse))
            (ComplexShape.up ℤ)).symm DerivedCategory.Q ≪≫
          Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso E.unitIso.symm
            (ComplexShape.up ℤ)) DerivedCategory.Q) ≪≫
      Functor.mapDerivedCategoryIdIso B
  haveI := hIsoG
  have hcompInv : IsIso ((E.functor.mapDerivedCategory ⋙
      E.inverse.mapDerivedCategory).map (F.mapDerivedCategory.map u)) :=
    E.inverse.mapDerivedCategory.map_isIso _
  have hId : IsIso ((𝟭 (DerivedCategory B)).map (F.mapDerivedCategory.map u)) :=
    (NatIso.isIso_map_iff hGG _).mp hcompInv
  exact hId

/-- A morphism in the small-étale derived category of a scheme is an isomorphism if its derived
pullback along a jointly surjective family of étale scheme morphisms is an isomorphism. -/
theorem schemeStack_etaleDerived_isIso_of_etaleCover
    (W : Scheme.{0})
    {A B : Db[schemeStack W]} (u : A ⟶ B)
    (hcov : ∀ x : W, ∃ (Z : Scheme.{0}) (r : Z ⟶ W),
      Etale r ∧ (∃ z : Z, r z = x) ∧
      IsIso ((dmStackDerivedPullback (schemeStackMap r) (DM[W]) (DM[Z])).map u)) :
    IsIso u := by
  classical
  let Zf : W → Scheme.{0} := fun x => (hcov x).choose
  let rf : ∀ x : W, Zf x ⟶ W := fun x => (hcov x).choose_spec.choose
  have hEt : ∀ x : W, Etale (rf x) := fun x => (hcov x).choose_spec.choose_spec.1
  have hHit : ∀ x : W, ∃ z : Zf x, rf x z = x := fun x => (hcov x).choose_spec.choose_spec.2.1
  have hIso : ∀ x : W,
      IsIso ((dmStackDerivedPullback (schemeStackMap (rf x)) (DM[W]) (DM[Zf x])).map u) :=
    fun x => (hcov x).choose_spec.choose_spec.2.2
  let Obj : W → AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor :=
    fun x =>
      haveI := hEt x
      ⟨AlgSpace.ofScheme.obj (Zf x), schemeStackMap (rf x), schemeStackMap_representableEtale (rf x)⟩
  have hcover : (etaleTopology (schemeStack W).toSchPseudofunctor).CoversTop Obj := by
    intro Q
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro P f _
      exact etaleSiteHom_isEtale (schemeStack W) (DM[W]) f
    · intro pt
      obtain ⟨UQ, aQ, haQ⟩ := Q.V.property.exists_etaleAtlas
      obtain ⟨uQ, huQ⟩ := etaleAtlas_points_surjective aQ haQ pt
      let tQ : StackInGroupoids.Hom (schemeStack UQ) (schemeStack W) :=
        (ofPresheafHom aQ).vcomp Q.v
      let φQ : UQ ⟶ W := yoneda.preimage (homOfStrongTrans tQ)
      have hφQ : yoneda.map φQ = homOfStrongTrans tQ := yoneda.map_preimage _
      let x : W := φQ uQ
      haveI : Etale (rf x) := hEt x
      obtain ⟨z, hz⟩ := hHit x
      let P := Limits.pullback φQ (rf x)
      let pUQ : P ⟶ UQ := Limits.pullback.fst φQ (rf x)
      let pZ : P ⟶ Zf x := Limits.pullback.snd φQ (rf x)
      haveI : Etale pUQ := inferInstance
      obtain ⟨p, hpUQ, -⟩ := Scheme.Pullback.exists_preimage_pullback uQ z hz.symm
      let φP : yoneda.obj P ⟶ Q.V.obj := yoneda.map pUQ ≫ aQ
      let vP : (ofAlgSpace (AlgSpace.ofScheme.obj P)).toSchPseudofunctor ⟶
          (schemeStack W).toSchPseudofunctor :=
        (ofPresheafHom φP).vcomp Q.v
      have hφP : MorphismProperty.presheaf @Etale φP := by
        have hstable : MorphismProperty.IsStableUnderComposition @Etale.{0} :=
          MorphismProperty.IsMultiplicative.toIsStableUnderComposition
        have hcomp : MorphismProperty.IsStableUnderComposition
            (MorphismProperty.presheaf @Etale.{0}) :=
          MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{0})
        have hf : MorphismProperty.presheaf @Etale.{0} (yoneda.map pUQ) :=
          MorphismProperty.relative_map (P := @Etale.{0}) (hf := ‹Etale pUQ›)
        exact MorphismProperty.comp_mem _ _ _ hf haQ.etale
      have hvP : IsRepresentableWith (HoldsViaSome @Etale) vP :=
        compositionRepresentableEtale (ofPresheafHom φP) Q.v
          (isRepresentableEtale_of_presheaf φP hφP) Q.isEtale
      let Pobj : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj P, vP, hvP⟩
      have hhomP : homOfStrongTrans vP = yoneda.map (pZ ≫ rf x) := by
        have h1 : homOfStrongTrans vP = yoneda.map pUQ ≫ homOfStrongTrans tQ := by
          ext b s
          rfl
        rw [h1, ← hφQ, ← Functor.map_comp, Limits.pullback.condition]
      have hhomZ : homOfStrongTrans ((ofPresheafHom (yoneda.map pZ)).vcomp (Obj x).v) =
          yoneda.map (pZ ≫ rf x) := by
        ext b s
        rfl
      have hisoZ : vP ≅ (ofPresheafHom (yoneda.map pZ)).vcomp (Obj x).v := by
        have e1 : ofPresheafHom (homOfStrongTrans vP) ≅ vP :=
          mapNatTransHomOfStrongTransIso vP
        have e2 : ofPresheafHom (homOfStrongTrans ((ofPresheafHom (yoneda.map pZ)).vcomp (Obj x).v)) ≅
            (ofPresheafHom (yoneda.map pZ)).vcomp (Obj x).v :=
          mapNatTransHomOfStrongTransIso _
        exact e1.symm ≪≫ eqToIso (congrArg ofPresheafHom (hhomP.trans hhomZ.symm)) ≪≫ e2
      let fQ : Pobj ⟶ Q := ⟨⟨φP⟩, Iso.refl _⟩
      let kZ : Pobj ⟶ Obj x := ⟨⟨yoneda.map pZ⟩, hisoZ⟩
      refine ⟨Pobj, fQ, ⟨x, ⟨kZ⟩⟩, ⟨schemePoint P p, ?_⟩⟩
      have hpt : Points.map (yoneda.map pUQ) (schemePoint P p) = schemePoint UQ uQ := by
        rw [← hpUQ]
        show Points.map (yoneda.map pUQ)
            (Points.mk ⟨Spec (P.residueField p),
              ⟨P.residueField p, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              P.fromSpecResidueField p⟩) =
          Points.mk ⟨Spec (UQ.residueField (pUQ p)),
            ⟨UQ.residueField (pUQ p), Field.toIsField _, ⟨Iso.refl _⟩⟩,
            UQ.fromSpecResidueField (pUQ p)⟩
        rw [Points.map_mk]
        apply Points.sound
        refine ⟨Spec (P.residueField p),
          ⟨P.residueField p, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
          Spec.map (pUQ.residueFieldMap p), ?_⟩
        show P.fromSpecResidueField p ≫ pUQ =
          Spec.map (pUQ.residueFieldMap p) ≫ UQ.fromSpecResidueField (pUQ p)
        exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField pUQ p).symm
      show Points.map (yoneda.map pUQ ≫ aQ) (schemePoint P p) = pt
      rw [pointsMap_comp, hpt]
      exact huQ
  refine derived_isIso_of_slices_isIso (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
    Obj hcover u ?_
  intro x
  haveI : Etale (rf x) := hEt x
  have het : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (rf x)) :=
    schemeStackMap_representableEtale (rf x)
  haveI : (normalChartSliceModules (schemeStack_isDeligneMumford W) (Obj x)).IsEquivalence :=
    normalChartSliceModules_isEquivalence (schemeStack W) (schemeStack_isDeligneMumford W) (Obj x)
  let F := SheafOfModules.overFunctor (TauCeti.SheafOfModules.ringCatSheaf
    (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) (Obj x)
  letI : Limits.PreservesFiniteLimits F := (sliceModuleRestriction_exact _ (Obj x)).1.1
  letI : Limits.PreservesFiniteColimits F := (sliceModuleRestriction_exact _ (Obj x)).1.2
  letI : F.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ (sliceModuleRestriction_exact _ (Obj x)).1.2
  let E := (normalChartSliceModules (schemeStack_isDeligneMumford W) (Obj x)).asEquivalence
  haveI : E.functor.Additive := preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (ofAlgSpace (Obj x).V).toSchPseudofunctor))) :=
    inferInstance
  let m := inducedEtaleRingedToposMorphism (schemeStackMap (rf x)) (schemeStack_isDeligneMumford W)
    (schemeStack_isDeligneMumford (Zf x))
  obtain ⟨e⟩ := etaleSchemeChartPullbackSliceIsoGeneral (schemeStack_isDeligneMumford W) (schemeStackMap (rf x)) het
  letI : (Sheaf.modulePullback
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (Zf x)).toSchPseudofunctor) m).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (Zf x)).toSchPseudofunctor) m).choose
  have hIso' : IsIso ((Sheaf.ringedToposTotalLeftPullback
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (Zf x)).toSchPseudofunctor) m).map u) :=
    hIso x
  exact isIso_mapDerivedCategory_of_equiv_comp E e
    (Sheaf.ringedToposTotalLeftPullback_onCochains
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (Zf x)).toSchPseudofunctor) m) u hIso'

/-- A morphism in the small-étale derived category of a Deligne--Mumford stack `S` is an
isomorphism if it becomes an isomorphism after derived pullback along a family of étale
refinements covering an étale surjective scheme atlas of `S`. -/
theorem dmStack_etaleDerived_isIso_of_atlasRefinement
    {S : StackInGroupoids.{0}} (hS : IsDeligneMumford S)
    {W : Scheme.{0}} (a : StackInGroupoids.Hom (schemeStack W) S)
    (het : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) a)
    {A B : Db[S]} (u : A ⟶ B)
    (hcov : ∀ x : W, ∃ (Z : Scheme.{0}) (r : Z ⟶ W)
      (g : StackInGroupoids.Hom (schemeStack Z) S),
      Etale r ∧ (∃ z : Z, r z = x) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Z).toSchPseudofunctor) (G := S.toSchPseudofunctor))
        ((schemeStackMap r).vcomp a) g) ∧
      IsIso ((dmStackDerivedPullback g hS (DM[Z])).map u)) :
    IsIso u := by
  refine etaleDerived_isIso_of_etaleSurjectiveSchemeCover hS a het hsurj u ?_
  refine schemeStack_etaleDerived_isIso_of_etaleCover W _ fun x => ?_
  obtain ⟨Z, r, g, hEt, hHit, ⟨α⟩, hIso⟩ := hcov x
  refine ⟨Z, r, hEt, hHit, ?_⟩
  have tri := dmEtaleDerivedTriangleComparison a (schemeStackMap r) g α (DM[W]) hS (DM[Z])
  exact (NatIso.isIso_map_iff tri u).mpr hIso

end HodgeAtoms.Stack
