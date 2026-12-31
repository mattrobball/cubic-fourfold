module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.stack_flf_chart_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.stack_flf_chart_realization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etale_site_helpers
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api

/-!
# Pushing étale scheme charts forward along a morphism of stack charts

Given a morphism `g_et : src'.object ⟶ src.object` between scheme-charted étale objects of a
Deligne–Mumford stack `Y`, we push étale scheme charts `T'` over `src'` forward to étale scheme
charts `etaleChartPush src' src g_et T'` over `src`, construct the natural isomorphism
`etaleChartPushIso` in `Y_et`, and relate `chartTestArrow` with `etaleChartBaseArrow`. We also
package Zariski opens `O : U.Opens` as étale charts `openChartObj`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- Initial element of a scheme-charted étale object. -/
abbrev etaleChartInitElem {X : SchPseudofunctor.{u}} (A : SchemeChartEtaleObjectData X) :
    A.object.V.obj.Elements :=
  Functor.elementsMk A.object.V.obj (op A.U) (A.chart.inv.hom.app (op A.U) (𝟙 A.U))

/-- The CoGrothendieck arrow between base points induced by a morphism of scheme charts. -/
def etaleChartBaseArrow {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object) :
    etaleElemToCoGroth src'.object (etaleChartInitElem src') ⟶
      etaleElemToCoGroth src.object (etaleChartInitElem src) :=
  let gBase : src'.U ⟶ src.U := dmEtaleChartMap (W := src) (W' := src') g_et
  let elemArr : etaleChartInitElem src ⟶
      (NatTrans.mapElements g_et.φ.hom).obj (etaleChartInitElem src') :=
    { hom := gBase.op
      map_val := by
        have hmap : AlgSpace.ofScheme.map gBase = src'.chart.inv ≫ g_et.φ ≫ src.chart.hom := by
          dsimp only [gBase]
          rw [dmEtaleChartMap_def, AlgSpace.ofScheme.map_preimage]
        have hnat := congrArg (fun m => m (𝟙 src.U)) (src.chart.inv.hom.naturality gBase.op)
        have h1 : src.object.V.obj.map gBase.op (src.chart.inv.hom.app (op src.U) (𝟙 src.U)) =
            src.chart.inv.hom.app (op src'.U) gBase :=
          hnat.symm.trans (congrArg (src.chart.inv.hom.app (op src'.U)) (Category.comp_id gBase))
        have h2 : gBase = (src'.chart.inv ≫ g_et.φ ≫ src.chart.hom).hom.app (op src'.U) (𝟙 src'.U) :=
          (Category.id_comp gBase).symm.trans
            (congrArg (fun m : AlgSpace.ofScheme.obj src'.U ⟶ AlgSpace.ofScheme.obj src.U =>
              m.hom.app (op src'.U) (𝟙 src'.U)) hmap)
        have hid : ∀ z, src.chart.inv.hom.app (op src'.U) (src.chart.hom.hom.app (op src'.U) z) = z :=
          fun z => congrArg (fun m => m.hom.app (op src'.U) z) src.chart.hom_inv_id
        exact h1.trans ((congrArg (src.chart.inv.hom.app (op src'.U)) h2).trans (hid _)) }
  etaleSiteHomToCoGroth g_et (etaleChartInitElem src') ≫ etaleElemHomToCoGroth src.object elemArr

theorem etaleChartBaseArrow_base {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object) :
    (etaleChartBaseArrow src' src g_et).base =
      𝟙 src'.U ≫ dmEtaleChartMap (W := src) (W' := src') g_et := by
  rfl

theorem etaleChartPush_isEtale {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)) :
    IsRepresentableWith (HoldsViaSome @Etale) (T'.object.v.vcomp (ofPresheafHom g_et.φ.hom)) := by
  let gBase : src'.U ⟶ src.U := dmEtaleChartMap (W := src) (W' := src') g_et
  have hφ_eq : g_et.φ = src'.chart.hom ≫ AlgSpace.ofScheme.map gBase ≫ src.chart.inv := by
    have hmap : AlgSpace.ofScheme.map gBase = src'.chart.inv ≫ g_et.φ ≫ src.chart.hom := by
      dsimp only [gBase]
      rw [dmEtaleChartMap_def, AlgSpace.ofScheme.map_preimage]
    rw [hmap]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hgb : Etale gBase := by
    dsimp only [gBase]
    rw [dmEtaleChartMap_def]
    have h : AlgSpace.ofScheme.preimage (src'.chart.inv ≫ g_et.φ ≫ src.chart.hom) =
        yoneda.preimage (src'.chart.inv.hom ≫ g_et.φ.hom ≫ src.chart.hom.hom) := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage]
      exact congrArg (fun f => f.hom) (AlgSpace.ofScheme.map_preimage _)
    rw [h]
    exact affineEtaleObject_hom_etale _ src'.chart src.chart g_et
  have hφ_et : IsEtaleSpaceHom g_et.φ := by
    rw [hφ_eq]
    exact isEtaleSpaceHom_comp _ _ (iso_isEtaleSpaceHom src'.chart)
      (isEtaleSpaceHom_comp _ _ ((schemeYoneda_morphism_isEtale_iff src.U src'.U gBase).1 hgb)
        (iso_isEtaleSpaceHom src.chart.symm))
  exact compositionRepresentableEtale T'.object.v (ofPresheafHom g_et.φ.hom)
    T'.object.isEtale ((isEtaleSpaceHom_iff g_et.φ).1 hφ_et)

/-- Push an étale scheme chart over `src'` forward along an étale morphism
`g_et : src'.object ⟶ src.object` to an étale scheme chart over `src`. -/
abbrev etaleChartPush {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)) :
    InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
  { object :=
      { V := T'.object.V
        v := T'.object.v.vcomp (ofPresheafHom g_et.φ.hom)
        isEtale := etaleChartPush_isEtale src' src g_et T' }
    U := T'.U
    chart := T'.chart }

/-- Pushing a chart forward composes `schemeChartToBase` with `dmEtaleChartMap g_et`. -/
theorem schemeChartToBase_etaleChartPush {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)) :
    schemeChartToBase (etaleChartPush src' src g_et T')
        (ofPresheafHom src.chart.hom.hom) =
      schemeChartToBase T' (ofPresheafHom src'.chart.hom.hom) ≫
        dmEtaleChartMap (W := src) (W' := src') g_et := by
  apply yoneda.map_injective
  rw [CategoryTheory.Functor.map_comp]
  have hL : yoneda.map (schemeChartToBase (etaleChartPush src' src g_et T')
        (ofPresheafHom src.chart.hom.hom)) =
      T'.chart.inv.hom ≫ HodgeAtoms.homOfStrongTransAlg T'.object.v ≫ g_et.φ.hom ≫
        src.chart.hom.hom := by
    have h := HodgeAtoms.schemeChartToBase_iso_chart_inv src.object.V src.U src.chart
      (etaleChartPush src' src g_et T') (ofPresheafHom src.chart.hom.hom) rfl
    have hcomp : HodgeAtoms.homOfStrongTransAlg
        (A := T'.object.V) (B := src.object.V)
        (T'.object.v.vcomp (ofPresheafHom g_et.φ.hom)) =
        HodgeAtoms.homOfStrongTransAlg T'.object.v ≫ g_et.φ.hom := by
      have h1 := (HodgeAtoms.Stack.homOfStrongTrans_functorial (C := Scheme.{u})).2.1
        T'.object.v (ofPresheafHom g_et.φ.hom)
      exact h1.trans (congrArg (HodgeAtoms.homOfStrongTransAlg T'.object.v ≫ ·)
        (HodgeAtoms.homOfStrongTransAlg_ofPresheafHom g_et.φ.hom))
    have h2 : (AlgSpace.ofScheme.map (schemeChartToBase (etaleChartPush src' src g_et T')
          (ofPresheafHom src.chart.hom.hom))).hom ≫ src.chart.inv.hom ≫ src.chart.hom.hom =
        (T'.chart.inv.hom ≫ HodgeAtoms.homOfStrongTransAlg T'.object.v ≫ g_et.φ.hom) ≫
          src.chart.hom.hom := by
      rw [← Category.assoc, ← h, hcomp, Category.assoc]
    have hid : src.chart.inv.hom ≫ src.chart.hom.hom = 𝟙 _ :=
      congrArg (fun f => f.hom) src.chart.inv_hom_id
    rw [hid, Category.comp_id] at h2
    exact h2.trans (by simp only [Category.assoc])
  have hR1 : yoneda.map (schemeChartToBase T' (ofPresheafHom src'.chart.hom.hom)) =
      T'.chart.inv.hom ≫ HodgeAtoms.homOfStrongTransAlg T'.object.v ≫ src'.chart.hom.hom := by
    have h := HodgeAtoms.schemeChartToBase_iso_chart_inv src'.object.V src'.U src'.chart
      T' (ofPresheafHom src'.chart.hom.hom) rfl
    have h2 : (AlgSpace.ofScheme.map (schemeChartToBase T'
          (ofPresheafHom src'.chart.hom.hom))).hom ≫ src'.chart.inv.hom ≫ src'.chart.hom.hom =
        (T'.chart.inv.hom ≫ HodgeAtoms.homOfStrongTransAlg T'.object.v) ≫ src'.chart.hom.hom := by
      rw [← Category.assoc, ← h]
    have hid : src'.chart.inv.hom ≫ src'.chart.hom.hom = 𝟙 _ :=
      congrArg (fun f => f.hom) src'.chart.inv_hom_id
    rw [hid, Category.comp_id] at h2
    exact h2.trans (Category.assoc _ _ _)
  have hR2 : yoneda.map (dmEtaleChartMap (W := src) (W' := src') g_et) =
      src'.chart.inv.hom ≫ g_et.φ.hom ≫ src.chart.hom.hom := by
    rw [dmEtaleChartMap_def, ← AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme.map_preimage]
    rfl
  rw [hL, hR1, hR2]
  have hid' : src'.chart.hom.hom ≫ src'.chart.inv.hom = 𝟙 _ :=
    congrArg (fun f => f.hom) src'.chart.hom_inv_id
  simp only [Category.assoc]
  rw [reassoc_of% hid']

/-- Push a morphism in the small étale site of `src'` forward to the small étale site of `src`. -/
def etaleChartPushMap {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    {T₁' T₂' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)}
    (f : T₁' ⟶ T₂') :
    etaleChartPush src' src g_et T₁' ⟶ etaleChartPush src' src g_et T₂' :=
  InducedCategory.homMk
    (EtaleSiteHom.ofComponents f.hom.φ
      (fun S x => ((ofPresheafHom g_et.φ.hom).app ⟨S⟩).toFunctor.mapIso (f.hom.α S x))
      (fun {S₁ S₂} u x => by
        let _ : Subsingleton ((((ofPresheafHom g_et.φ.hom).app ⟨S₂⟩).toFunctor.obj
          ((T₁'.object.v.app ⟨S₂⟩).toFunctor.obj (ULift.up (Discrete.mk (T₁'.object.V.obj.map u x))))) ⟶
          ((ofAlgSpace src.object.V).toSchPseudofunctor.map u.toLoc).toFunctor.obj
            (((ofPresheafHom g_et.φ.hom).app ⟨S₁⟩).toFunctor.obj
              ((T₂'.object.v.app ⟨S₁⟩).toFunctor.obj
                (ULift.up (Discrete.mk (f.hom.φ.hom.app S₁ x)))))) :=
          HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
            _ _ _
        exact Subsingleton.elim _ _))

/-- Pushing a morphism forward preserves `dmEtaleChartMap`. -/
theorem dmEtaleChartMap_etaleChartPushMap {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    {T₁' T₂' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)}
    (f : T₁' ⟶ T₂') :
    dmEtaleChartMap (Z := ofAlgSpace src.object.V)
        (W := etaleChartPush src' src g_et T₂') (W' := etaleChartPush src' src g_et T₁')
        (etaleChartPushMap src' src g_et f).hom =
      dmEtaleChartMap (Z := ofAlgSpace src'.object.V) (W := T₂') (W' := T₁') f.hom := by
  rw [dmEtaleChartMap_def, dmEtaleChartMap_def]
  rfl

/-- Naturality of the component isomorphisms for `etaleChartPushIso`. -/
private theorem etaleChartPushIso_hom_nat {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object))
    {S₁ S₂ : Scheme.{u}ᵒᵖ} (u : S₁ ⟶ S₂) (x : T'.object.V.obj.obj S₁) :
    ((((relativeChartSiteFunctor src'.object).obj T').v.naturality u.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk x))) ≫
      (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
        (g_et.α S₁ ((T'.object.v.app ⟨S₁⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as).hom =
      (g_et.α S₂ ((T'.object.v.app ⟨S₂⟩).toFunctor.obj
          (ULift.up (Discrete.mk (T'.object.V.obj.map u x)))).down.as).hom ≫
        (((relativeChartSiteFunctor src.object).obj (etaleChartPush src' src g_et T')).v.app
            ⟨S₂⟩).toFunctor.map
          (⟨by exact NatTrans.naturality_apply (𝟙 T'.object.V : T'.object.V ⟶ T'.object.V).hom u x⟩ :
            (ULift.up (Discrete.mk ((𝟙 T'.object.V : T'.object.V ⟶ T'.object.V).hom.app S₂
              (T'.object.V.obj.map u x)))) ⟶
              (ULift.up (Discrete.mk (T'.object.V.obj.map u
                ((𝟙 T'.object.V : T'.object.V ⟶ T'.object.V).hom.app S₁ x))))) ≫
        ((((relativeChartSiteFunctor src.object).obj (etaleChartPush src' src g_et T')).v.naturality
            u.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((𝟙 T'.object.V : T'.object.V ⟶ T'.object.V).hom.app S₁ x)))) := by
  let y₁ := ((T'.object.v.app ⟨S₁⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as
  let y₂ := ((T'.object.v.app ⟨S₂⟩).toFunctor.obj
    (ULift.up (Discrete.mk (T'.object.V.obj.map u x)))).down.as
  have hy : y₂ = src'.object.V.obj.map u y₁ :=
    Discrete.eq_of_hom ((T'.object.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
  have hnat_g := EtaleSiteHom.α_naturality g_et u y₁
  have hnat_T : (T'.object.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
      eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hy) := Subsingleton.elim _ _
  have hid_hom : ∀ (m : (ULift.up (Discrete.mk ((𝟙 T'.object.V : T'.object.V ⟶ T'.object.V).hom.app S₂
          (T'.object.V.obj.map u x)))) ⟶
          (ULift.up (Discrete.mk (T'.object.V.obj.map u
            ((𝟙 T'.object.V : T'.object.V ⟶ T'.object.V).hom.app S₁ x))))),
      (((relativeChartSiteFunctor src.object).obj (etaleChartPush src' src g_et T')).v.app
          ⟨S₂⟩).toFunctor.map m = 𝟙 _ := fun m => by
    have hm : m = 𝟙 _ := Subsingleton.elim _ _
    rw [hm]
    exact CategoryTheory.Functor.map_id _ _
  erw [hid_hom, Category.id_comp]
  have key : ∀ (z : src'.object.V.obj.obj S₂) (hz : z = src'.object.V.obj.map u y₁)
      (hφ : g_et.φ.hom.app S₂ z = src.object.V.obj.map u (g_et.φ.hom.app S₁ y₁)),
      ((src'.object.v.app ⟨S₂⟩).toFunctor.map
          (eqToHom (congrArg (fun w => ULift.up (Discrete.mk w)) hz)) ≫
        (src'.object.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk y₁))) ≫
        (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (g_et.α S₁ y₁).hom =
      (g_et.α S₂ z).hom ≫
        ((src.object.v.app ⟨S₂⟩).toFunctor.map
          (((ofPresheafHom g_et.φ.hom).app ⟨S₂⟩).toFunctor.map
            (eqToHom (congrArg (fun w => ULift.up (Discrete.mk w)) hz))) ≫
          (src.object.v.app ⟨S₂⟩).toFunctor.map
            (eqToHom (congrArg (fun w => ULift.up (Discrete.mk w))
              (NatTrans.naturality_apply g_et.φ.hom u y₁))) ≫
          (src.object.v.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (g_et.φ.hom.app S₁ y₁)))) := by
    rintro z rfl _
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact hnat_g
  have hL : ((((relativeChartSiteFunctor src'.object).obj T').v.naturality u.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk x))) =
      (src'.object.v.app ⟨S₂⟩).toFunctor.map
        (eqToHom (congrArg (fun w => ULift.up (Discrete.mk w)) hy)) ≫
      (src'.object.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk y₁)) := by
    change 𝟙 _ ≫ (src'.object.v.app ⟨S₂⟩).toFunctor.map
        ((T'.object.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫
        𝟙 _ ≫ (src'.object.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk y₁)) ≫
        𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id, hnat_T]
    rfl
  have hR : ((((relativeChartSiteFunctor src.object).obj (etaleChartPush src' src g_et T')).v.naturality
      u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) =
      (src.object.v.app ⟨S₂⟩).toFunctor.map
        (((ofPresheafHom g_et.φ.hom).app ⟨S₂⟩).toFunctor.map
          (eqToHom (congrArg (fun w => ULift.up (Discrete.mk w)) hy))) ≫
      (src.object.v.app ⟨S₂⟩).toFunctor.map
        (eqToHom (congrArg (fun w => ULift.up (Discrete.mk w))
          (NatTrans.naturality_apply g_et.φ.hom u y₁))) ≫
      (src.object.v.naturality u.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk (g_et.φ.hom.app S₁ y₁))) := by
    change 𝟙 _ ≫ (src.object.v.app ⟨S₂⟩).toFunctor.map _ ≫ 𝟙 _ ≫
        (src.object.v.naturality u.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (g_et.φ.hom.app S₁ y₁))) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
    rw [← CategoryTheory.Functor.map_comp_assoc]
    congr 2
    exact Subsingleton.elim _ _
  erw [hL, hR]
  exact key y₂ hy (by rw [hy]; exact NatTrans.naturality_apply g_et.φ.hom u y₁)

/-- Canonical isomorphism in `Y_et` between the stack étale object of `T'` over `src'` and the
stack étale object of `etaleChartPush src' src g_et T'` over `src`, with identity underlying
algebraic space morphism. -/
def etaleChartPushIso {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)) :
    (relativeChartSiteFunctor src'.object).obj T' ≅
      (relativeChartSiteFunctor src.object).obj (etaleChartPush src' src g_et T') where
  hom :=
    EtaleSiteHom.ofComponents (𝟙 T'.object.V)
      (fun S x => g_et.α S ((T'.object.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as)
      (fun u x => etaleChartPushIso_hom_nat src' src g_et T' u x)
  inv :=
    EtaleSiteHom.ofComponents (𝟙 T'.object.V)
      (fun S x => (g_et.α S ((T'.object.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as).symm)
      (fun {S₁ S₂} u x => by
        have h := etaleChartPushIso_hom_nat src' src g_et T' u x
        have hid1 : ∀ (m : (ULift.up (Discrete.mk ((𝟙 T'.object.V : T'.object.V ⟶ T'.object.V).hom.app S₂
                (T'.object.V.obj.map u x)))) ⟶
                (ULift.up (Discrete.mk (T'.object.V.obj.map u
                  ((𝟙 T'.object.V : T'.object.V ⟶ T'.object.V).hom.app S₁ x))))),
            (((relativeChartSiteFunctor src.object).obj (etaleChartPush src' src g_et T')).v.app
                ⟨S₂⟩).toFunctor.map m = 𝟙 _ := fun m => by
          have hm : m = 𝟙 _ := Subsingleton.elim _ _
          rw [hm]
          exact CategoryTheory.Functor.map_id _ _
        have hid2 : ∀ (m : (ULift.up (Discrete.mk ((𝟙 T'.object.V : T'.object.V ⟶ T'.object.V).hom.app S₂
                (T'.object.V.obj.map u x)))) ⟶
                (ULift.up (Discrete.mk (T'.object.V.obj.map u
                  ((𝟙 T'.object.V : T'.object.V ⟶ T'.object.V).hom.app S₁ x))))),
            (((relativeChartSiteFunctor src'.object).obj T').v.app
                ⟨S₂⟩).toFunctor.map m = 𝟙 _ := fun m => by
          have hm : m = 𝟙 _ := Subsingleton.elim _ _
          rw [hm]
          exact CategoryTheory.Functor.map_id _ _
        erw [hid1, Category.id_comp] at h
        erw [hid2, Category.id_comp]
        rw [← cancel_epi (g_et.α S₂ ((T'.object.v.app ⟨S₂⟩).toFunctor.obj
              (ULift.up (Discrete.mk (T'.object.V.obj.map u x)))).down.as).hom,
          ← cancel_mono ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
              (g_et.α S₁ ((T'.object.v.app ⟨S₁⟩).toFunctor.obj
                (ULift.up (Discrete.mk x))).down.as).hom)]
        simp only [Category.assoc, Iso.symm_hom, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id]
        erw [Category.comp_id, Iso.hom_inv_id_assoc]
        exact h.symm)
  hom_inv_id := by
    refine EtaleSiteHom.ext_α (Category.id_comp _) (fun S x => heq_of_eq ?_)
    rw [EtaleSiteHom.comp_α_hom]
    have hof : ∀ {U W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (φ : U.V ⟶ W.V)
        (α : ∀ (R : Scheme.{u}ᵒᵖ) (y : U.V.obj.obj R),
          (U.v.app ⟨R⟩).toFunctor.obj (ULift.up (Discrete.mk y)) ≅
            (W.v.app ⟨R⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app R y))))
        nat (R : Scheme.{u}ᵒᵖ) (y : U.V.obj.obj R),
        ((EtaleSiteHom.ofComponents φ α nat).α R y).hom = (α R y).hom := by
      intro U W φ α nat R y
      change (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α nat).iso ⟨R⟩)).hom.app
          (ULift.up (Discrete.mk y)) = (α R y).hom
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    have hid_α : (EtaleSiteHom.α (𝟙 ((relativeChartSiteFunctor src'.object).obj T')) S x).hom = 𝟙 _ := by
      change (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp
          (𝟙 ((relativeChartSiteFunctor src'.object).obj T') :
            (relativeChartSiteFunctor src'.object).obj T' ⟶ _).iso ⟨S⟩)).hom.app
          (ULift.up (Discrete.mk x)) = 𝟙 _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    rw [hof, hof, hid_α]
    exact (g_et.α S _).hom_inv_id
  inv_hom_id := by
    refine EtaleSiteHom.ext_α (Category.id_comp _) (fun S x => heq_of_eq ?_)
    rw [EtaleSiteHom.comp_α_hom]
    have hof : ∀ {U W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (φ : U.V ⟶ W.V)
        (α : ∀ (R : Scheme.{u}ᵒᵖ) (y : U.V.obj.obj R),
          (U.v.app ⟨R⟩).toFunctor.obj (ULift.up (Discrete.mk y)) ≅
            (W.v.app ⟨R⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app R y))))
        nat (R : Scheme.{u}ᵒᵖ) (y : U.V.obj.obj R),
        ((EtaleSiteHom.ofComponents φ α nat).α R y).hom = (α R y).hom := by
      intro U W φ α nat R y
      change (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α nat).iso ⟨R⟩)).hom.app
          (ULift.up (Discrete.mk y)) = (α R y).hom
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    have hid_α : (EtaleSiteHom.α (𝟙 ((relativeChartSiteFunctor src.object).obj
        (etaleChartPush src' src g_et T'))) S x).hom = 𝟙 _ := by
      change (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp
          (𝟙 ((relativeChartSiteFunctor src.object).obj (etaleChartPush src' src g_et T')) :
            (relativeChartSiteFunctor src.object).obj (etaleChartPush src' src g_et T') ⟶ _).iso
          ⟨S⟩)).hom.app (ULift.up (Discrete.mk x)) = 𝟙 _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    rw [hof, hof, hid_α]
    exact (g_et.α S _).inv_hom_id

theorem etaleChartPushIso_hom_φ {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)) :
    (etaleChartPushIso src' src g_et T').hom.φ = 𝟙 T'.object.V := by rfl

theorem etaleChartPushIso_inv_φ {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)) :
    (etaleChartPushIso src' src g_et T').inv.φ = 𝟙 T'.object.V := by rfl

theorem etaleChartPushIso_elem_eq {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)) :
    etaleElemToCoGroth ((relativeChartSiteFunctor src.object).obj (etaleChartPush src' src g_et T'))
        ((NatTrans.mapElements (etaleChartPushIso src' src g_et T').hom.φ.hom).obj
          (etaleChartInitElem T')) =
      etaleElemToCoGroth ((relativeChartSiteFunctor src.object).obj (etaleChartPush src' src g_et T'))
        (etaleChartInitElem (etaleChartPush src' src g_et T')) := by
  rw [etaleChartPushIso_hom_φ]
  rfl

/-- `etaleChartPushIso` is natural in `f : T₁' ⟶ T₂'`. -/
theorem etaleChartPushIso_naturality {Y : StackInGroupoids.{u}}
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    {T₁' T₂' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)}
    (f : T₁' ⟶ T₂') :
    (relativeChartSiteFunctor src'.object).map f ≫ (etaleChartPushIso src' src g_et T₂').hom =
      (etaleChartPushIso src' src g_et T₁').hom ≫
        (relativeChartSiteFunctor src.object).map (etaleChartPushMap src' src g_et f) := by
  have hφ : ((relativeChartSiteFunctor src'.object).map f ≫
        (etaleChartPushIso src' src g_et T₂').hom).φ =
      ((etaleChartPushIso src' src g_et T₁').hom ≫
        (relativeChartSiteFunctor src.object).map (etaleChartPushMap src' src g_et f)).φ := by
    change f.hom.φ ≫ 𝟙 T₂'.object.V = 𝟙 T₁'.object.V ≫ f.hom.φ
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine EtaleSiteHom.ext_α hφ (fun S x => ?_)
  have hof : ∀ {Z : SchPseudofunctor.{u}} {U W : AlgebraicSpaceEtaleObject Z} (φ : U.V ⟶ W.V)
      (α : ∀ (R : Scheme.{u}ᵒᵖ) (y : U.V.obj.obj R),
        (U.v.app ⟨R⟩).toFunctor.obj (ULift.up (Discrete.mk y)) ≅
          (W.v.app ⟨R⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app R y))))
      nat (R : Scheme.{u}ᵒᵖ) (y : U.V.obj.obj R),
      ((EtaleSiteHom.ofComponents φ α nat).α R y).hom = (α R y).hom := by
    intro Z U W φ α nat R y
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α nat).iso ⟨R⟩)).hom.app
        (ULift.up (Discrete.mk y)) = (α R y).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  refine (heq_of_eq (EtaleSiteHom.comp_α_hom _ _ S x)).trans ?_
  refine HEq.trans ?_ (heq_of_eq (EtaleSiteHom.comp_α_hom _ _ S x).symm)
  have hL1 : (((relativeChartSiteFunctor src'.object).map f).α S x).hom =
      (src'.object.v.app ⟨S⟩).toFunctor.map (f.hom.α S x).hom := hof _ _ _ _ _
  have hL2 : (((etaleChartPushIso src' src g_et T₂').hom).α S
        (((relativeChartSiteFunctor src'.object).map f).φ.hom.app S x)).hom =
      (g_et.α S ((T₂'.object.v.app ⟨S⟩).toFunctor.obj
        (ULift.up (Discrete.mk (f.hom.φ.hom.app S x)))).down.as).hom := hof _ _ _ _ _
  have hR1 : (((etaleChartPushIso src' src g_et T₁').hom).α S x).hom =
      (g_et.α S ((T₁'.object.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as).hom :=
    hof _ _ _ _ _
  have hR2 : (((relativeChartSiteFunctor src.object).map (etaleChartPushMap src' src g_et f)).α S
        (((etaleChartPushIso src' src g_et T₁').hom).φ.hom.app S x)).hom =
      (src.object.v.app ⟨S⟩).toFunctor.map
        (((ofPresheafHom g_et.φ.hom).app ⟨S⟩).toFunctor.map (f.hom.α S x).hom) := by
    refine (hof _ _ _ _ _).trans ?_
    change (src.object.v.app ⟨S⟩).toFunctor.map ((etaleChartPushMap src' src g_et f).hom.α S x).hom = _
    congr 1
    exact hof _ _ _ _ _
  rw [hL1, hL2, hR1, hR2]
  have h1 : ∀ {a b : src'.object.V.obj.obj S} (h : a = b),
      (src'.object.v.app ⟨S⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) h)) ≫
        (g_et.α S b).hom =
      (g_et.α S a).hom ≫
        (src.object.v.app ⟨S⟩).toFunctor.map
          (((ofPresheafHom g_et.φ.hom).app ⟨S⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) h))) := by
    rintro a _ rfl
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    exact ((congrArg ((g_et.α S a).hom ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _)).symm
  have hf : (f.hom.α S x).hom = eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
      (Discrete.eq_of_hom (f.hom.α S x).hom)) := Subsingleton.elim _ _
  rw [hf]
  exact heq_of_eq (h1 (Discrete.eq_of_hom (f.hom.α S x).hom))

/-- `etaleChartPushIso` intertwines `sliceChartArrow` with `g_et`. -/
theorem etaleChartPushIso_comp_sliceChartArrow {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)) :
    (etaleChartPushIso src' src g_et T').hom ≫
        sliceChartArrow hY src.object (etaleChartPush src' src g_et T').object =
      sliceChartArrow hY src'.object T'.object ≫ g_et := by
  have hφ : (𝟙 T'.object.V) ≫ sliceMap (etaleChartPush src' src g_et T').object =
      sliceMap T'.object ≫ g_et.φ := by
    rw [Category.id_comp]
    apply ObjectProperty.hom_ext
    have h1 := (HodgeAtoms.Stack.homOfStrongTrans_functorial (C := Scheme.{u})).2.1
      T'.object.v (ofPresheafHom g_et.φ.hom)
    exact h1.trans (congrArg (HodgeAtoms.homOfStrongTransAlg T'.object.v ≫ ·)
      (HodgeAtoms.homOfStrongTransAlg_ofPresheafHom g_et.φ.hom))
  refine EtaleSiteHom.ext_α hφ (fun S x => ?_)
  have hof : ∀ {U W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (φ : U.V ⟶ W.V)
      (α : ∀ (R : Scheme.{u}ᵒᵖ) (y : U.V.obj.obj R),
        (U.v.app ⟨R⟩).toFunctor.obj (ULift.up (Discrete.mk y)) ≅
          (W.v.app ⟨R⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app R y))))
      nat (R : Scheme.{u}ᵒᵖ) (y : U.V.obj.obj R),
      ((EtaleSiteHom.ofComponents φ α nat).α R y).hom = (α R y).hom := by
    intro U W φ α nat R y
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α nat).iso ⟨R⟩)).hom.app
        (ULift.up (Discrete.mk y)) = (α R y).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  refine (heq_of_eq (EtaleSiteHom.comp_α_hom _ _ S x)).trans ?_
  refine HEq.trans ?_ (heq_of_eq (EtaleSiteHom.comp_α_hom _ _ S x).symm)
  have hL1 : ((etaleChartPushIso src' src g_et T').hom.α S x).hom =
      (g_et.α S ((T'.object.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as).hom :=
    hof _ _ _ _ _
  have hL2 : ((sliceChartArrow hY src.object (etaleChartPush src' src g_et T').object).α S
        ((etaleChartPushIso src' src g_et T').hom.φ.hom.app S x)).hom = 𝟙 _ := hof _ _ _ _ _
  have hR1 : ((sliceChartArrow hY src'.object T'.object).α S x).hom = 𝟙 _ := hof _ _ _ _ _
  rw [hL1, hL2, hR1]
  exact heq_of_eq ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Compatibility of `chartTestArrow` with `etaleChartPushIso` and `etaleChartBaseArrow`. -/
theorem etaleSiteHomToCoGroth_pushIso_comp_chartTestArrow {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object)) :
    etaleSiteHomToCoGroth (etaleChartPushIso src' src g_et T').hom (etaleChartInitElem T') ≫
        eqToHom (etaleChartPushIso_elem_eq src' src g_et T') ≫
        chartTestArrow hY src (etaleChartPush src' src g_et T') =
      chartTestArrow hY src' T' ≫ etaleChartBaseArrow src' src g_et := by
  let T_c := etaleChartPush src' src g_et T'
  let θ := etaleChartPushIso src' src g_et T'
  let gBase : src'.U ⟶ src.U := dmEtaleChartMap (W := src) (W' := src') g_et
  let gT' : T'.U ⟶ src'.U := schemeChartToBase T' (ofPresheafHom src'.chart.hom.hom)
  let gT : T'.U ⟶ src.U := schemeChartToBase T_c (ofPresheafHom src.chart.hom.hom)
  have hgT : gT = gT' ≫ gBase := schemeChartToBase_etaleChartPush src' src g_et T'
  have hcomp_site :
      etaleSiteHomToCoGroth θ.hom (etaleChartInitElem T') ≫
        eqToHom (etaleChartPushIso_elem_eq src' src g_et T') ≫
        etaleSiteHomToCoGroth (sliceChartArrow hY src.object T_c.object) (etaleChartInitElem T_c) =
      etaleSiteHomToCoGroth (θ.hom ≫ sliceChartArrow hY src.object T_c.object) (etaleChartInitElem T') := by
    have h := (etaleSiteHomToCoGroth_comp θ.hom (sliceChartArrow hY src.object T_c.object)
      (etaleChartInitElem T')).symm
    have he : etaleChartPushIso_elem_eq src' src g_et T' = rfl := rfl
    rw [he, eqToHom_refl, Category.id_comp]
    exact h
  have hslice := etaleChartPushIso_comp_sliceChartArrow hY src' src g_et T'
  have hφ_eq : (θ.hom ≫ sliceChartArrow hY src.object T_c.object).φ =
      (sliceChartArrow hY src'.object T'.object ≫ g_et).φ := congrArg (fun m => m.φ) hslice
  have helem_obj : (NatTrans.mapElements (θ.hom ≫ sliceChartArrow hY src.object T_c.object).φ.hom).obj
        (etaleChartInitElem T') =
      (NatTrans.mapElements (sliceChartArrow hY src'.object T'.object ≫ g_et).φ.hom).obj
        (etaleChartInitElem T') := by
    change Functor.elementsMk src.object.V.obj (op T'.U) _ =
      Functor.elementsMk src.object.V.obj (op T'.U) _
    rw [hφ_eq]; rfl
  have hsteq : ∀ {a b : (relativeChartSiteFunctor src'.object).obj T' ⟶ src.object}
      (hab : a = b) (he : etaleElemToCoGroth src.object
        ((NatTrans.mapElements a.φ.hom).obj (etaleChartInitElem T')) =
        etaleElemToCoGroth src.object
          ((NatTrans.mapElements b.φ.hom).obj (etaleChartInitElem T'))),
      etaleSiteHomToCoGroth a (etaleChartInitElem T') =
        etaleSiteHomToCoGroth b (etaleChartInitElem T') ≫ eqToHom he.symm := by
    intro a b hab he
    subst hab
    exact (Category.comp_id _).symm
  have hsite_rw := hsteq hslice (congrArg (etaleElemToCoGroth src.object) helem_obj)
  have hcomp_elem_v : ∀ {j j' j'' : src.object.V.obj.Elements} (a : j ⟶ j') (b : j' ⟶ j''),
      etaleElemHomToCoGroth src.object (a ≫ b) =
        etaleElemHomToCoGroth src.object b ≫ etaleElemHomToCoGroth src.object a := by
    intro j j' j'' a b
    have hcomp : ∀ {x y z : (ofAlgSpace src.object.V).toSchPseudofunctor.CoGrothendieck}
        (p : x ⟶ y) (q : y ⟶ z) (r : x ⟶ z), r.base = p.base ≫ q.base →
        (Pseudofunctor.CoGrothendieck.map src.object.v).map r =
          (Pseudofunctor.CoGrothendieck.map src.object.v).map p ≫
            (Pseudofunctor.CoGrothendieck.map src.object.v).map q := by
      intro x y z p q r hr
      have h0 : r = p ≫ q := by
        ext
        · exact hr
        · let _ : Subsingleton (x.fiber ⟶
            ((ofAlgSpace src.object.V).toSchPseudofunctor.map r.base.op.toLoc).toFunctor.obj z.fiber) :=
            HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
              _ _ _
          exact Subsingleton.elim _ _
      rw [h0, CategoryTheory.Functor.map_comp]
    exact hcomp _ _ _ rfl
  have helem_eq : ∀ {j₁ j₂ : src.object.V.obj.Elements} (hj : j₁ = j₂)
      (a : etaleChartInitElem src ⟶ j₁) (b : etaleChartInitElem src ⟶ j₂)
      (hab : HEq a.hom.unop b.hom.unop),
      eqToHom (congrArg (etaleElemToCoGroth src.object) hj.symm) ≫
          etaleElemHomToCoGroth src.object a =
        etaleElemHomToCoGroth src.object b := by
    intro j₁ j₂ hj a b hab
    subst hj
    have ha : a = b := by
      ext
      exact eq_of_heq hab
    subst ha
    exact Category.id_comp _
  obtain ⟨elemArr_c, helemArr_c, hcta_c⟩ := chartTestArrow_def hY src T_c
  obtain ⟨elemArr', helemArr', hcta'⟩ := chartTestArrow_def hY src' T'
  rw [hcta_c, hcta']
  dsimp only [etaleChartBaseArrow]
  rw [← Category.assoc, Category.assoc (etaleSiteHomToCoGroth θ.hom _), reassoc_of% hcomp_site,
    hsite_rw, Category.assoc]
  have hnat_g' := etaleSiteHomToCoGroth_naturality g_et elemArr'
  rw [Category.assoc, ← Category.assoc (etaleElemHomToCoGroth src'.object elemArr'), hnat_g',
    Category.assoc, ← Category.assoc (etaleSiteHomToCoGroth (sliceChartArrow hY src'.object T'.object) _)]
  erw [← etaleSiteHomToCoGroth_comp]
  apply congrArg (etaleSiteHomToCoGroth (sliceChartArrow hY src'.object T'.object ≫ g_et)
    (etaleChartInitElem T') ≫ ·)
  rw [← hcomp_elem_v]
  refine helem_eq helem_obj _ _ (heq_of_eq ?_)
  change elemArr_c.hom.unop = elemArr'.hom.unop ≫ gBase
  rw [helemArr_c, helemArr']
  exact hgT

theorem openChartObj_isEtale (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (O : U.Opens) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (ofPresheafHom (AlgSpace.ofScheme.map O.ι ≫ e.inv).hom) :=
  (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map O.ι ≫ e.inv)).mp
    (isEtaleSpaceHom_comp (AlgSpace.ofScheme.map O.ι) e.inv
      ((schemeYoneda_morphism_isEtale_iff U O.toScheme O.ι).1 inferInstance)
      (iso_isEtaleSpaceHom e.symm))

/-- An open subscheme `O : U.Opens` defines an étale chart object over any algebraic space `X`
identified with `U` via `e : X ≅ AlgSpace.ofScheme.obj U`. -/
abbrev openChartObj (X : AlgSpace.{u}) (U : Scheme.{u}) (e : X ≅ AlgSpace.ofScheme.obj U)
    (O : U.Opens) :
    InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object) :=
  { object :=
      { V := AlgSpace.ofScheme.obj O.toScheme
        v := ofPresheafHom (AlgSpace.ofScheme.map O.ι ≫ e.inv).hom
        isEtale := openChartObj_isEtale X U e O }
    U := O.toScheme
    chart := Iso.refl _ }

theorem schemeChartToBase_openChartObj (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (O : U.Opens) :
    schemeChartToBase (openChartObj X U e O) (ofPresheafHom e.hom.hom) = O.ι := by
  have h := HodgeAtoms.schemeChartToBase_iso_chart_inv X U e (openChartObj X U e O)
    (ofPresheafHom e.hom.hom) rfl
  have h2 : (openChartObj X U e O).chart.inv.hom ≫
      HodgeAtoms.homOfStrongTransAlg (A := AlgSpace.ofScheme.obj O.toScheme) (B := X)
        (openChartObj X U e O).object.v = (AlgSpace.ofScheme.map O.ι ≫ e.inv).hom :=
    (Category.id_comp _).trans
      (HodgeAtoms.homOfStrongTransAlg_ofPresheafHom (AlgSpace.ofScheme.map O.ι ≫ e.inv).hom)
  have h3 : (AlgSpace.ofScheme.map (schemeChartToBase (openChartObj X U e O)
        (ofPresheafHom e.hom.hom))).hom ≫ e.inv.hom =
      (AlgSpace.ofScheme.map O.ι).hom ≫ e.inv.hom := h.symm.trans h2
  have h4 : AlgSpace.ofScheme.map (schemeChartToBase (openChartObj X U e O)
        (ofPresheafHom e.hom.hom)) ≫ e.inv =
      AlgSpace.ofScheme.map O.ι ≫ e.inv := ObjectProperty.hom_ext _ h3
  exact AlgSpace.ofScheme.map_injective ((Iso.cancel_iso_hom_right _ _ e.symm).mp h4)

end HodgeAtoms.Stack
