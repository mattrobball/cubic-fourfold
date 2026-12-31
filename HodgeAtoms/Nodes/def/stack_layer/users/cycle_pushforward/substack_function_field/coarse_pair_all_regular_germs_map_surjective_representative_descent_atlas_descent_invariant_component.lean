module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import TauCeti.CategoryTheory.ConcreteCategory.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The component of a representative on the atlas chart comes from a global function
on the scheme `D` of the chart, invariant under every pair of maps `T ⟶ D` whose
composites to the atlas give isomorphic maps to `W`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent.invariant_component"]
theorem coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasDescent_invariantComponent {B : Scheme.{u}}
    (X : StackOver B)
    (W : IntegralClosedSubstack X)
    (r : rationalSectionRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))
    (T0 D : Scheme.{u})
    (p0 : StackInGroupoids.Hom (schemeStack T0) W.W.toStack)
    (hEt0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
    (ι : D ⟶ T0) (hι : IsOpenImmersion ι)
    (hCD : ∀ (T : Scheme.{u})
      (g : AlgSpace.ofScheme.obj T ⟶ (atlasOpenChart T0 p0 hEt0 D ι hι).V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom)
            (atlasOpenChart T0 p0 hEt0 D ι hι).v) t ∈ r.1.1) :
    ∃ f : globalFunctions (yoneda.obj D),
      (∀ (T : Scheme.{u}) (a b : T ⟶ D),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((ofPresheafHom (yoneda.map (a ≫ ι))).vcomp
            (show (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor.StrongTrans
              W.W.toStack.toSchPseudofunctor from p0))
          ((ofPresheafHom (yoneda.map (b ≫ ι))).vcomp
            (show (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor.StrongTrans
              W.W.toStack.toSchPseudofunctor from p0))) →
        globalFunctionsMap (yoneda.map a) f = globalFunctionsMap (yoneda.map b) f) ∧
      r.2.1 (op ⟨atlasOpenChart T0 p0 hEt0 D ι hι, hCD⟩) =
        (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app
            (op (atlasOpenChart T0 p0 hEt0 D ι hι))
            (globalFunctionsMap
              (eqToHom (show (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj = yoneda.obj D from by
                rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
                exact AlgSpace.ofScheme_obj_obj D)) f) := by
  have hsheaf : Presheaf.IsSheaf (etaleTopology W.W.toStack.toSchPseudofunctor)
      (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat) :=
    structurePresheaf_isSheaf _
  haveI : IsIso (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
      (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)) :=
    CategoryTheory.isIso_toSheafify _ hsheaf
  have hg0 : ∃ g0 : globalFunctions (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj,
      ConcreteCategory.hom ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
        (op (atlasOpenChart T0 p0 hEt0 D ι hι))) g0 =
      r.2.1 (op ⟨atlasOpenChart T0 p0 hEt0 D ι hι, hCD⟩) := by
    refine ⟨ConcreteCategory.hom (asIso ((toSheafify
        (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app
        (op (atlasOpenChart T0 p0 hEt0 D ι hι)))).inv
      (r.2.1 (op ⟨atlasOpenChart T0 p0 hEt0 D ι hι, hCD⟩)), ?_⟩
    have hid : (asIso ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app
        (op (atlasOpenChart T0 p0 hEt0 D ι hι)))).inv ≫
        (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app
        (op (atlasOpenChart T0 p0 hEt0 D ι hι)) = 𝟙 _ := Iso.inv_hom_id _
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans (by rw [hid]; rfl)
  obtain ⟨g0, hg0⟩ := hg0
  -- The global function on `D` induced by `g0` along the identification of the chart with `D`.
  refine ⟨globalFunctionsMap (eqToHom (show yoneda.obj D =
      (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj from by
      rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
      exact (AlgSpace.ofScheme_obj_obj D).symm)) g0, ?_, ?_⟩
  · intro T a b hθ
    obtain ⟨θ⟩ := hθ
    have hDMW : IsDeligneMumford W.W.toStack := closedSubstack_is_delignemumford X W
    have hW : IsAlgebraicSpace (chartFibrePresheaf (atlasOpenChart T0 p0 hEt0 D ι hι)
        (atlasOpenChart T0 p0 hEt0 D ι hι)) :=
      chartFibrePresheaf_isAlgebraicSpace W.W.toStack hDMW _ _
    have hv : IsRepresentableWith (HoldsViaSome @Etale)
        (show (ofAlgSpace ⟨chartFibrePresheaf (atlasOpenChart T0 p0 hEt0 D ι hι)
            (atlasOpenChart T0 p0 hEt0 D ι hι), hW⟩).toSchPseudofunctor.StrongTrans
          W.W.toStack.toSchPseudofunctor from
          ofPresheafHom (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
            (atlasOpenChart T0 p0 hEt0 D ι hι)) ≫
            (atlasOpenChart T0 p0 hEt0 D ι hι).v) :=
      compositionRepresentableEtale _
        (atlasOpenChart T0 p0 hEt0 D ι hι).v
        ((isEtaleSpaceHom_iff _).mp (chartFibreFst_isEtale _ _ hW))
        (atlasOpenChart T0 p0 hEt0 D ι hι).isEtale
    have hRob : ∀ (S : Scheme.{u})
        (g : AlgSpace.ofScheme.obj S ⟶ (chartFibreObject hW hv).V) (t : S),
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
            ((ofPresheafHom g.hom).vcomp (chartFibreObject hW hv).v) t ∈ r.1.1 := by
      intro S g t
      have hC := hCD S (g ≫ ObjectProperty.homMk
        (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
          (atlasOpenChart T0 p0 hEt0 D ι hι))) t
      have hmod : Pseudofunctor.StrongTrans.Modification
          ((ofPresheafHom g.hom).vcomp (chartFibreObject hW hv).v)
          ((ofPresheafHom (g ≫ ObjectProperty.homMk
            (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
              (atlasOpenChart T0 p0 hEt0 D ι hι))).hom).vcomp
            (atlasOpenChart T0 p0 hEt0 D ι hι).v) := by
        have eL : (chartFibreObject hW hv).v =
            ofPresheafHom (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
              (atlasOpenChart T0 p0 hEt0 D ι hι)) ≫
              (atlasOpenChart T0 p0 hEt0 D ι hι).v := rfl
        have eR : (g ≫ ObjectProperty.homMk
              (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
                (atlasOpenChart T0 p0 hEt0 D ι hι))).hom =
            g.hom ≫ chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
              (atlasOpenChart T0 p0 hEt0 D ι hι) := rfl
        rw [eL, eR]
        have ev1 : (ofPresheafHom g.hom).vcomp
              (ofPresheafHom (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
                (atlasOpenChart T0 p0 hEt0 D ι hι)) ≫
                (atlasOpenChart T0 p0 hEt0 D ι hι).v) =
            ofPresheafHom g.hom ≫
              ofPresheafHom (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
                (atlasOpenChart T0 p0 hEt0 D ι hι)) ≫
                (atlasOpenChart T0 p0 hEt0 D ι hι).v := rfl
        have ev2 : (ofPresheafHom (g.hom ≫ chartFibreFst
                (atlasOpenChart T0 p0 hEt0 D ι hι)
                (atlasOpenChart T0 p0 hEt0 D ι hι))).vcomp
              (atlasOpenChart T0 p0 hEt0 D ι hι).v =
            ofPresheafHom (g.hom ≫ chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
                (atlasOpenChart T0 p0 hEt0 D ι hι)) ≫
              (atlasOpenChart T0 p0 hEt0 D ι hι).v := rfl
        rw [ev1, ev2]
        exact ((Pseudofunctor.StrongTrans.associator
            (ofPresheafHom g.hom)
            (ofPresheafHom (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
              (atlasOpenChart T0 p0 hEt0 D ι hι)))
            (atlasOpenChart T0 p0 hEt0 D ι hι).v).inv ≫
          Pseudofunctor.StrongTrans.whiskerRight
            (Pseudofunctor.ofPresheafMapComp g.hom
              (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
                (atlasOpenChart T0 p0 hEt0 D ι hι))).inv
            (atlasOpenChart T0 p0 hEt0 D ι hι).v).as
      have hpt : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
            ((ofPresheafHom g.hom).vcomp (chartFibreObject hW hv).v) t =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
            ((ofPresheafHom (g ≫ ObjectProperty.homMk
              (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
                (atlasOpenChart T0 p0 hEt0 D ι hι))).hom).vcomp
              (atlasOpenChart T0 p0 hEt0 D ι hι).v) t := by
        exact StackPoints.ofScheme_eq_of_modification hmod t
      rwa [hpt]
    have hgF : ∃ gF : globalFunctions (chartFibreObject hW hv).V.obj,
        ConcreteCategory.hom ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op (chartFibreObject hW hv))) gF =
        r.2.1 (op ⟨chartFibreObject hW hv, hRob⟩) := by
      refine ⟨ConcreteCategory.hom (asIso ((toSheafify
          (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app
          (op (chartFibreObject hW hv)))).inv
        (r.2.1 (op ⟨chartFibreObject hW hv, hRob⟩)), ?_⟩
      have hid : (asIso ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app
          (op (chartFibreObject hW hv)))).inv ≫
          (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app
          (op (chartFibreObject hW hv)) = 𝟙 _ := Iso.inv_hom_id _
      exact (ConcreteCategory.comp_apply _ _ _).symm.trans (by rw [hid]; rfl)
    obtain ⟨gF, hgF⟩ := hgF
    have hcomp1 := r.2.2 ((ObjectProperty.homMk (chartFibreProj₁ hW hv)).op :
      (op ⟨atlasOpenChart T0 p0 hEt0 D ι hι, hCD⟩) ⟶
        (op ⟨chartFibreObject hW hv, hRob⟩))
    have hcomp2 := r.2.2 ((ObjectProperty.homMk (chartFibreProj₂ hW hv)).op :
      (op ⟨atlasOpenChart T0 p0 hEt0 D ι hι, hCD⟩) ⟶
        (op ⟨chartFibreObject hW hv, hRob⟩))
    have hr1 : ConcreteCategory.hom
        ((sheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).map (chartFibreProj₁ hW hv).op)
        (r.2.1 (op ⟨atlasOpenChart T0 p0 hEt0 D ι hι, hCD⟩)) =
        r.2.1 (op ⟨chartFibreObject hW hv, hRob⟩) := hcomp1
    have hr2 : ConcreteCategory.hom
        ((sheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).map (chartFibreProj₂ hW hv).op)
        (r.2.1 (op ⟨atlasOpenChart T0 p0 hEt0 D ι hι, hCD⟩)) =
        r.2.1 (op ⟨chartFibreObject hW hv, hRob⟩) := hcomp2
    have heq1 : ConcreteCategory.hom
        ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op (chartFibreObject hW hv)))
        (ConcreteCategory.hom
          ((structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat).map (chartFibreProj₁ hW hv).op) g0) =
        ConcreteCategory.hom
        ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op (chartFibreObject hW hv))) gF := by
      rw [hgF]
      refine (NatTrans.naturality_apply (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor) (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)) (chartFibreProj₁ hW hv).op g0).trans ?_
      rw [hg0]
      exact hr1
    have heq2 : ConcreteCategory.hom
        ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op (chartFibreObject hW hv)))
        (ConcreteCategory.hom
          ((structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat).map (chartFibreProj₂ hW hv).op) g0) =
        ConcreteCategory.hom
        ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op (chartFibreObject hW hv))) gF := by
      rw [hgF]
      refine (NatTrans.naturality_apply (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor) (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)) (chartFibreProj₂ hW hv).op g0).trans ?_
      rw [hg0]
      exact hr2
    have hidF : (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op (chartFibreObject hW hv)) ≫
        (asIso ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app
          (op (chartFibreObject hW hv)))).inv = 𝟙 _ := Iso.hom_inv_id (asIso ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor) (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app (op (chartFibreObject hW hv))))
    have h1eq : ConcreteCategory.hom
        ((structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).map (chartFibreProj₁ hW hv).op) g0 = gF := by
      have h := congrArg (ConcreteCategory.hom
        (asIso ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app
          (op (chartFibreObject hW hv)))).inv) heq1
      exact (Iso.hom_inv_id_apply (asIso ((toSheafify
          (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op (chartFibreObject hW hv))))
        (ConcreteCategory.hom
          ((structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat).map (chartFibreProj₁ hW hv).op) g0)).symm.trans
        (h.trans (Iso.hom_inv_id_apply (asIso ((toSheafify
          (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op (chartFibreObject hW hv)))) gF))
    have h2eq : ConcreteCategory.hom
        ((structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).map (chartFibreProj₂ hW hv).op) g0 = gF := by
      have h := congrArg (ConcreteCategory.hom
        (asIso ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app
          (op (chartFibreObject hW hv)))).inv) heq2
      exact (Iso.hom_inv_id_apply (asIso ((toSheafify
          (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op (chartFibreObject hW hv))))
        (ConcreteCategory.hom
          ((structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat).map (chartFibreProj₂ hW hv).op) g0)).symm.trans
        (h.trans (Iso.hom_inv_id_apply (asIso ((toSheafify
          (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op (chartFibreObject hW hv)))) gF))
    have he1 : ConcreteCategory.hom
        ((structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).map (chartFibreProj₁ hW hv).op) g0 =
        globalFunctionsMap (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
          (atlasOpenChart T0 p0 hEt0 D ι hι)) g0 := rfl
    have he2 : ConcreteCategory.hom
        ((structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).map (chartFibreProj₂ hW hv).op) g0 =
        globalFunctionsMap (chartFibreSnd (atlasOpenChart T0 p0 hEt0 D ι hι)
          (atlasOpenChart T0 p0 hEt0 D ι hι)) g0 := rfl
    have hfg : globalFunctionsMap (chartFibreFst (atlasOpenChart T0 p0 hEt0 D ι hι)
          (atlasOpenChart T0 p0 hEt0 D ι hι)) g0 =
        globalFunctionsMap (chartFibreSnd (atlasOpenChart T0 p0 hEt0 D ι hι)
          (atlasOpenChart T0 p0 hEt0 D ι hι)) g0 :=
      he1.symm.trans (h1eq.trans (h2eq.symm.trans he2))
    obtain ⟨p, hpfst, hpsnd⟩ :=
      atlasOpenChart_chartFibreElement T0 p0 hEt0 D ι hι a b θ
    have hτfst : yonedaEquiv.symm p ≫ chartFibreFst
          (atlasOpenChart T0 p0 hEt0 D ι hι) (atlasOpenChart T0 p0 hEt0 D ι hι) =
        yoneda.map a ≫ eqToHom (show yoneda.obj D =
          (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj from by
          rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
          exact (AlgSpace.ofScheme_obj_obj D).symm) := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
      show p.fst.as = _
      rw [hpfst]
      have hpa : (AlgSpace.ofScheme.map a).hom.app (op T) (𝟙 T) = a := by
        rw [AlgSpace.ofScheme_map_hom]
        exact Category.id_comp a
      rw [hpa]
      simp only [eqToHom_app]
      exact eq_of_heq ((cast_heq _ _).trans (TauCeti.eqToHom_apply_heq
        (Functor.congr_obj (show yoneda.obj D =
          (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj from by
          rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
          exact (AlgSpace.ofScheme_obj_obj D).symm) (op T)) a).symm)
    have hτsnd : yonedaEquiv.symm p ≫ chartFibreSnd
          (atlasOpenChart T0 p0 hEt0 D ι hι) (atlasOpenChart T0 p0 hEt0 D ι hι) =
        yoneda.map b ≫ eqToHom (show yoneda.obj D =
          (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj from by
          rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
          exact (AlgSpace.ofScheme_obj_obj D).symm) := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
      show p.snd.as = _
      rw [hpsnd]
      have hpb : (AlgSpace.ofScheme.map b).hom.app (op T) (𝟙 T) = b := by
        rw [AlgSpace.ofScheme_map_hom]
        exact Category.id_comp b
      rw [hpb]
      simp only [eqToHom_app]
      exact eq_of_heq ((cast_heq _ _).trans (TauCeti.eqToHom_apply_heq
        (Functor.congr_obj (show yoneda.obj D =
          (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj from by
          rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
          exact (AlgSpace.ofScheme_obj_obj D).symm) (op T)) b).symm)
    rw [globalFunctionsMap_comp_apply, ← hτfst, ← globalFunctionsMap_comp_apply,
      hfg, globalFunctionsMap_comp_apply, hτsnd, ← globalFunctionsMap_comp_apply]
  · have hcomp : globalFunctionsMap (eqToHom (show
        (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj = yoneda.obj D from by
        rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
        exact AlgSpace.ofScheme_obj_obj D))
        (globalFunctionsMap (eqToHom (show yoneda.obj D =
          (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj from by
          rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
          exact (AlgSpace.ofScheme_obj_obj D).symm)) g0) = g0 := by
      rw [globalFunctionsMap_comp_apply]
      simp only [eqToHom_trans, eqToHom_refl]
      exact globalFunctionsMap_id_apply g0
    rw [hcomp]
    exact hg0.symm

end HodgeAtoms.Stack
