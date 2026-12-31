module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.def.stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.along.api
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.marked_affine
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.marked_chart_map
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.curve_cartesian_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction

public section
open Opposite CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack AlgebraicTopology.Singular
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- An affine test admits a schematic presentation and a pointwise cotangent identification. -/
theorem verticalCotangentSchematicAlpha (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    [hDclosed : (degreeStableMapProperty V n β).IsClosedUnderMapObj]
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization V n β)) (i : Fin n)
    (g : (stableMapDMRealization V n β).X.toSchPseudofunctor ⟶ markedCurveStack n)
    (j : (degreeStableMapProperty V n β).fullsubcategory ⟶
      ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).comp
        (stableMapDMRealization V n β).X.toSchPseudofunctor)
    (hj : IsSliceInclusion.{1,0,0,1} (degreeStableMapProperty V n β).fullsubcategory j)
    (hg : Nonempty (liftStrongTrans.{1}
        (j ≫ ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).whiskerLeft g) ≫
        markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ)) ≅
        degreeForgetfulMorphism V n β))
    (L : StackFiniteLocallyFreeModule (stableMapDMRealization V n β).X)
    (eL : stackFiniteLocallyFree_toEtale L ≅ stableMapPsiPowerCotangentModule V n β hM.1
      (chosenStableMapMarkedCotangentPresentation V n β hM.1) i)
    (R : CommRingCat.{0}) (x : (stableMapDMRealization V n β).X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
    ∃ (P : PointedPrestableFamily (Spec R) n)
      (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
        yoneda.obj P.total),
      e.hom ≫ yoneda.map P.toBase =
          (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom ∧
      (∀ j, yoneda.map (P.marking j) ≫ e.inv =
        ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom) ∧
      Nonempty ((L.pullback ⟨Spec R, x⟩).obj ≅
        HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine P.toBase (P.marking i)) := by
  obtain ⟨s, η, hη⟩ := exists_inclFibre_obj_eq
    (F := (degreeStableMapProperty V n β).fullsubcategory) x
  obtain ⟨hi, _⟩ := hj
  have hjx : (j.app ⟨op (Over.mk s)⟩).toFunctor.obj η = x := by
    have h := congrArg (fun F => F.obj η) (hi (Over.mk s))
    exact h.trans hη
  obtain ⟨hgc⟩ := hg
  let ηup : ((degreeStableMapProperty V n β).fullsubcategory.comp catULift.{1}).obj
      ⟨op (Over.mk s)⟩ := ULiftHom.objUp.{1, 1} η
  let eη := (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp hgc ⟨op (Over.mk s)⟩)).app ηup
  have hLfam : (((liftStrongTrans.{1}
        (j ≫ ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).whiskerLeft g) ≫
        markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))).app
        ⟨op (Over.mk s)⟩).toFunctor.obj ηup).obj.of =
      MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x) := by
    show (((markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))).app
        ⟨op (Over.mk s)⟩).toFunctor.obj
        (ULiftHom.objUp ((g.app ⟨op (Spec R)⟩).toFunctor.obj
          ((j.app ⟨op (Over.mk s)⟩).toFunctor.obj η)))).obj.of =
      MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)
    rw [markedCurveStackLiftToFamilies_app_obj_of, hjx]
    exact rfl
  have hRfam : (((degreeForgetfulMorphism V n β).app
        ⟨op (Over.mk s)⟩).toFunctor.obj ηup).obj.of =
      MarkedCurveFamily.ofPointed η.obj.of.obj.curve :=
    forgetfulMorphismOn_app_obj_of (degreeStableMapProperty V n β) ⟨op (Over.mk s)⟩ ηup
  let isoFam : MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x) ≅
      MarkedCurveFamily.ofPointed η.obj.of.obj.curve :=
    eqToIso hLfam.symm ≪≫ ((ObjectProperty.ι _).mapIso eη).hom.iso ≪≫ eqToIso hRfam
  let e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
      yoneda.obj η.obj.of.obj.curve.total :=
    ⟨isoFam.hom.1.left.hom, isoFam.inv.1.left.hom, by
      have h := congrArg (fun φ : MarkedCurveSections.familyOf
          ((g.app ⟨op (Spec R)⟩).toFunctor.obj x) ⟶
          MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x) =>
        φ.1.left.hom) isoFam.hom_inv_id
      rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
      exact h, by
      have h := congrArg (fun φ : MarkedCurveFamily.ofPointed η.obj.of.obj.curve ⟶
          MarkedCurveFamily.ofPointed η.obj.of.obj.curve => φ.1.left.hom) isoFam.inv_hom_id
      rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
      exact h⟩
  have hb : e.hom ≫ yoneda.map η.obj.of.obj.curve.toBase =
      (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom :=
    congrArg InducedCategory.Hom.hom (Over.w isoFam.hom.1)
  have hm : ∀ j, yoneda.map (η.obj.of.obj.curve.marking j) ≫ e.inv =
      ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom :=
    fun j => congrArg InducedCategory.Hom.hom (isoFam.inv.2 j)
  let p := chosenStableMapMarkedCotangentPresentation V n β hM.1
  let s_x : StackInGroupoids.Hom (schemeStack (Spec R)) (stableMapDMRealization V n β).X :=
    (StackInGroupoids.yonedaEquiv (Spec R) (stableMapDMRealization V n β).X).inverse.obj x
  have hx_id : (s_x.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 (Spec R)⟩⟩ ≅ x :=
    (Cat.Hom.toNatIso ((stableMapDMRealization V n β).X.toSchPseudofunctor.mapId
      ⟨op (Spec R)⟩)).app x
  have hL : Nonempty ((s_x.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 (Spec R)⟩⟩ ≅
      SliceExtension.mk (F := (degreeStableMapProperty V n β).fullsubcategory) s η) :=
    ⟨hx_id ≪≫ eqToIso hη.symm⟩
  obtain ⟨g₂, cart, hsec⟩ := stableMap_curve_twoCartesian_and_section V n β (Over.mk s)
    hM.1 p s_x η hL
  obtain ⟨ht⟩ := hsec i
  obtain ⟨e1⟩ := section_pullback_cotangent p i (schemeStack_isDeligneMumford (Spec R))
    (schemeStack_isDeligneMumford η.obj.of.obj.curve.total) s_x
    (schemeStackMap η.obj.of.obj.curve.toBase) g₂ cart
    (schemeStackMap (η.obj.of.obj.curve.marking i)) ht
  obtain ⟨e2⟩ := stackFiniteLocallyFree_toEtale_pullback_iso s_x hM.1
    (schemeStack_isDeligneMumford (Spec R)) L
  let B := stackFiniteLocallyFree_pullback s_x L
  have e3 : rationalSectionPullbackTarget s_x (schemeStack_isDeligneMumford (Spec R)) hM.1
        (stackFiniteLocallyFree_toEtale L) ≅
      rationalSectionPullbackTarget s_x (schemeStack_isDeligneMumford (Spec R)) hM.1
        (stableMapPsiPowerCotangentModule V n β hM.1 p i) :=
    (SheafOfModules.restrictScalars
        (structureSheafComparison (stableMapDMRealization V n β).X).hom ⋙
      CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing (stableMapDMRealization V n β).X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (Spec R)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism s_x hM.1 (schemeStack_isDeligneMumford (Spec R))) ⋙
      SheafOfModules.restrictScalars (structureSheafComparison (schemeStack (Spec R))).inv).mapIso eL
  have eB : stackFiniteLocallyFree_toEtale B ≅
      (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack (Spec R))).inv).obj
        (stackSectionCotangentModule (schemeStack_isDeligneMumford (Spec R))
          (schemeStack_isDeligneMumford η.obj.of.obj.curve.total)
          (schemeStackMap η.obj.of.obj.curve.toBase)
          (schemeStackMap (η.obj.of.obj.curve.marking i))) :=
    e2.symm ≪≫ e3 ≪≫ e1
  haveI : TauCeti.SheafOfModules.IsInvertible
      (HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine
        η.obj.of.obj.curve.toBase (η.obj.of.obj.curve.marking i)) :=
    gwMarkedSectionCotangentLine_isInvertible_ofPointed η.obj.of.obj.curve i
  obtain ⟨a⟩ := stackSectionCotangent_iso_normalChartEtaleModule
    η.obj.of.obj.curve.toBase (η.obj.of.obj.curve.marking i)
  have hcomp : SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (schemeStack (Spec R))).inv ⋙
      SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (schemeStack (Spec R))).hom = 𝟭 _ := by
    rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.hom_inv_id]
    rfl
  have c := (SheafOfModules.restrictScalars.{1}
    (structureSheafComparison (schemeStack (Spec R))).hom).mapIso eB
  rw [← Functor.comp_obj, hcomp, Functor.id_obj] at c
  obtain ⟨αB⟩ := stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule (Spec R)
    (schemeStack_isDeligneMumford (Spec R)) B _ ⟨inferInstance, inferInstance⟩ (c ≪≫ a)
  let z : (stableMapDMRealization V n β).X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
  let u : (⟨Spec R, (s_x.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 (Spec R)⟩⟩⟩ :
      (stableMapDMRealization V n β).X.toSchPseudofunctor.CoGrothendieck) ⟶ z :=
    ⟨𝟙 (Spec R), hx_id.hom ≫
      (Cat.Hom.toNatIso ((stableMapDMRealization V n β).X.toSchPseudofunctor.mapId
        ⟨op (Spec R)⟩)).inv.app x⟩
  refine ⟨η.obj.of.obj.curve, e, hb, hm, ⟨?_⟩⟩
  exact (Scheme.Modules.pullbackId (Spec R)).symm.app (L.pullback z).obj ≪≫
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj u.base (L.pullback z)).symm ≪≫
    (ObjectProperty.ι _).mapIso (stackFiniteLocallyFree_trans L u) ≪≫ αB

/-- A family of cotangent identifications natural on affine charts represents
marked lifts along the classifying map. -/
theorem verticalCotangentAssembly {X : StackInGroupoids.{0}} {n : ℕ} (i : Fin n)
    (g : X.toSchPseudofunctor ⟶ markedCurveStack n) (L : StackFiniteLocallyFreeModule X)
    (key : ∀ (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩),
      ∃ (P : PointedPrestableFamily (Spec R) n)
        (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
          yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase =
            (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom ∧
        (∀ j, yoneda.map (P.marking j) ≫ e.inv =
          ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom))
    (α : ∀ (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (P : PointedPrestableFamily (Spec R) n)
      (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
        yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase =
          (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom →
        (∀ j, yoneda.map (P.marking j) ≫ e.inv =
          ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom) →
        ((L.pullback ⟨Spec R, x⟩).obj ≅
          HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine P.toBase (P.marking i)))
    (hu : ∀ {R A : CommRingCat.{0}} (f : R ⟶ A)
      (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩) (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (t : (⟨Spec A, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, y⟩)
      (ht : t.base = Spec.map f)
      (P_A : PointedPrestableFamily (Spec A) n)
      (e_A : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec A)⟩).toFunctor.obj x)).space.left.obj ≅
        yoneda.obj P_A.total)
      (hbA : e_A.hom ≫ yoneda.map P_A.toBase =
        (MarkedCurveSections.familyOf ((g.app ⟨op (Spec A)⟩).toFunctor.obj x)).space.hom.hom)
      (hmA : ∀ j, yoneda.map (P_A.marking j) ≫ e_A.inv =
        ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec A)⟩).toFunctor.obj x)).marking j).hom)
      (P_R : PointedPrestableFamily (Spec R) n)
      (e_R : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.left.obj ≅
        yoneda.obj P_R.total)
      (hbR : e_R.hom ≫ yoneda.map P_R.toBase =
        (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.hom.hom)
      (hmR : ∀ j, yoneda.map (P_R.marking j) ≫ e_R.inv =
        ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj y)).marking j).hom)
      (φ : P_A.total ⟶ P_R.total)
      (hφ : e_A.hom ≫ yoneda.map φ =
        ((MarkedCurveSections.familyHom ((Pseudofunctor.CoGrothendieck.map g).map t).fiber).left.hom ≫
          Limits.pullback.fst
            (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.hom.hom
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map t.base).hom) ≫ e_R.hom)
      (hq : φ ≫ P_R.toBase = P_A.toBase ≫ t.base)
      (ha : P_A.marking i ≫ φ = t.base ≫ P_R.marking i),
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (L.pullback ⟨Spec R, y⟩)).symm ≫
          (stackFiniteLocallyFree_trans L t).hom.hom ≫ (α A x P_A e_A hbA hmA).hom =
        (Scheme.Modules.pullback t.base).map (α R y P_R e_R hbR hmR).hom ≫
          HodgeAtoms.Nodes.Concepts.schemeSectionCotangentPullback P_R.toBase (P_R.marking i)
            P_A.toBase (P_A.marking i) t.base φ t.base hq ha) :
    IsMarkedCotangentRepresentationAlong i g L := by
  apply (isMarkedCotangentRepresentationAlong_iff i g).mpr
  intro obj sections
  choose P e hPbase hPmark using key
  let hα := fun R x => α R x (P R x) (e R x) (hPbase R x) (hPmark R x)
  have hE := fun (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (N : ModuleCat.{0} R) =>
    markedLift_affine_equiv L x N
      (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)) i
      (P R x).toBase ((P R x).marking i) ((P R x).marking_comp_toBase i)
      (e R x) (hPbase R x) (hPmark R x i) (hα R x)
  choose E hE using hE
  refine ⟨E, ?_⟩
  intro R A f x y t ht N P' gHom hl hr ω ω' hω
  obtain ⟨φ, hφ, hq, ha⟩ := markedLift_chart_arrow
    ((Pseudofunctor.CoGrothendieck.map g).map t)
    (P A x) (e A x) (hPbase A x) (hPmark A x)
    (P R y) (e R y) (hPbase R y) (hPmark R y)
  let p := (MarkedCurveSections.familyHom
      ((Pseudofunctor.CoGrothendieck.map g).map t).fiber).left.hom ≫
    Limits.pullback.fst
      (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.hom.hom
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map t.base).hom
  have hφ' : (e A x).hom ≫ yoneda.map φ = p ≫ (e R y).hom :=
    hφ.trans (Category.assoc _ _ _).symm
  exact markedLift_chart_map L f x y t ht
    (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj y))
    (MarkedCurveSections.familyOf ((g.app ⟨op (Spec A)⟩).toFunctor.obj x)) i
    (P R y).toBase ((P R y).marking i) (P A x).toBase ((P A x).marking i)
    (e R y) (e A x) (hPmark R y i) (hPmark A x i) p φ hφ' hq (ha i) N P'
    (hα R y) (hα A x)
    (hu f x y t ht (P A x) (e A x) (hPbase A x) (hPmark A x)
      (P R y) (e R y) (hPbase R y) (hPmark R y) φ hφ' hq (ha i))
    gHom hl hr ω ω' hω _ _ (hE R y N ω) (hE A x P' ω')

end HodgeAtoms
