module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.def.stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.def.stack_layer.spaceRep_etalePres_mod
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_factor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.chart_pullback_scalars
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped TensorProduct ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
private theorem exists_faithfullyFlat_affineAtlasChart
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (p : SmoothAtlas X.toSchPseudofunctor)
    (U : AffineEtaleChart X) :
    let hY : IsDeligneMumford (schemeStack p.U) := schemeStack_isDeligneMumford p.U
    let R := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object)
    ∃ (W : AffineEtaleChart (schemeStack p.U))
      (_ : IsAffineEtaleObject W.object)
      (s : (sectionPairPresheaf p.map U.object hX hY).obj (op W.object))
      (eR : globalFunctions U.object.V.obj ≃+* R)
      (eA : globalFunctions W.object.V.obj ≃+*
        (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object))
      (θ : Γ(U.U, ⊤) ≃+* globalFunctions U.object.V.obj)
      (θ' : Γ(W.U, ⊤) ≃+* globalFunctions W.object.V.obj)
      (a : Γ(U.U, ⊤) →+* Γ(W.U, ⊤)),
      (∀ g, eR g = chartRingSection X U.object g) ∧
      (∀ g, eA g = chartRingSection (schemeStack p.U) W.object g) ∧
      (∀ r, globalFunctionsMap s.1.hom (θ r) = θ' (a r)) ∧
      (eA.toRingHom.comp ((globalFunctionsMap s.1.hom).comp eR.symm.toRingHom)).FaithfullyFlat := by
  classical
  dsimp only
  let _ : ∀ (F G : SchPseudofunctor.{0}), Category (F.StrongTrans G) :=
    fun F G => CategoryTheory.Pseudofunctor.StrongTrans.homCategory (F := F) (G := G)
  let hY : IsDeligneMumford (schemeStack p.U) := schemeStack_isDeligneMumford p.U
  have _ : IsAffine U.U := IsAffine.of_isIso U.specIso.hom
  let chartInvStack : StackInGroupoids.Hom (schemeStack U.U)
      (ofAlgSpace U.object.V) :=
    HodgeAtoms.Stack.ofPresheafHom U.chart.inv.hom
  let t : StackInGroupoids.Hom (schemeStack U.U) X :=
    Pseudofunctor.StrongTrans.vcomp chartInvStack U.object.v
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
    compositionRepresentableEtale chartInvStack U.object.v
      (isRepresentableWithEtale_ofPresheafMap_iso U.chart.symm) U.object.isEtale
  obtain ⟨Rrep, π, hgSmooth, hgSurj⟩ :=
    SmoothAtlas.atlasPullback_smooth_surj_etale_presentation X p t
  let g : π.U ⟶ U.U := yoneda.preimage (π.a ≫ Rrep.toBase)
  let eR : π.U ⟶ p.U := yoneda.preimage (π.a ≫ Rrep.toSource)
  have hg : Smooth g := hgSmooth
  have hg' : Surjective g := hgSurj
  have heR : Etale eR := etale_of_atlas_toSource Rrep ht π
  have hcov : (Set.univ : Set U.U) ⊆
      ⋃ V : π.U.affineOpens, g '' (V : Set π.U) := by
    intro u _
    obtain ⟨x, hx⟩ := hg'.surj u
    obtain ⟨V, hVaff, hxV, -⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (X := π.U) (U := ⊤) (x := x) (by trivial)
    refine Set.mem_iUnion.mpr ⟨⟨V, hVaff⟩, ?_⟩
    exact ⟨x, hxV, hx⟩
  have hopen : ∀ V : π.U.affineOpens, IsOpen (g '' (V : Set π.U)) := by
    intro V
    exact g.isOpenMap _ (V : π.U.Opens).isOpen
  obtain ⟨sfin, hsfin⟩ :=
    isCompact_univ.elim_finite_subcover
      (fun V : π.U.affineOpens => g '' (V : Set π.U)) hopen hcov
  let C : sfin → CommRingCat.{0} := fun i => Γ((i.1 : π.U.Opens), ⊤)
  let Pring : CommRingCat.{0} := CommRingCat.of (∀ i : sfin, (C i : Type 0))
  let Wsch : Scheme.{0} := Spec Pring
  let coprodIso : (∐ fun i : sfin => Spec (C i)) ≅ Wsch :=
    asIso (sigmaSpec C)
  let j' : Wsch ⟶ π.U :=
    coprodIso.inv ≫ Limits.Sigma.desc (fun i : sfin =>
      (Scheme.isoSpec (i.1 : π.U.Opens)).inv ≫ (i.1 : π.U.Opens).ι)
  have hjEtale : Etale j' := by
    have hcomp : ∀ i : sfin, Etale
        ((Scheme.isoSpec (i.1 : π.U.Opens)).inv ≫ (i.1 : π.U.Opens).ι) := by
      intro i
      infer_instance
    have hdesc : Etale (Limits.Sigma.desc (fun i : sfin =>
        (Scheme.isoSpec (i.1 : π.U.Opens)).inv ≫ (i.1 : π.U.Opens).ι)) :=
      Stacks.AlgebraicGeometry.etale_sigmaDesc _ hcomp
    exact inferInstanceAs (Etale (coprodIso.inv ≫ _))
  let eW : Wsch ⟶ p.U := j' ≫ eR
  let φsch : Wsch ⟶ U.U := j' ≫ g
  have heW : Etale eW := inferInstance
  have hφSmooth : Smooth φsch := inferInstance
  have hφFlat : Flat φsch := inferInstance
  have hφSurj : Surjective φsch := by
    have hdesc_eq : Limits.Sigma.desc (fun i : sfin =>
        (Scheme.isoSpec (i.1 : π.U.Opens)).inv ≫ (i.1 : π.U.Opens).ι) ≫ g =
      Limits.Sigma.desc (fun i : sfin =>
        ((Scheme.isoSpec (i.1 : π.U.Opens)).inv ≫ (i.1 : π.U.Opens).ι) ≫ g) := by
      apply Limits.Sigma.hom_ext
      intro i
      simp
    have hφ_eq : φsch = coprodIso.inv ≫ Limits.Sigma.desc (fun i : sfin =>
        ((Scheme.isoSpec (i.1 : π.U.Opens)).inv ≫ (i.1 : π.U.Opens).ι) ≫ g) := by
      dsimp only [φsch, j']
      rw [Category.assoc, hdesc_eq]
    have hdescSurj : Surjective (Limits.Sigma.desc (fun i : sfin =>
        ((Scheme.isoSpec (i.1 : π.U.Opens)).inv ≫ (i.1 : π.U.Opens).ι) ≫ g)) := by
      apply AlgebraicGeometry.Surjective.sigmaDesc_of_union_range_eq_univ
      refine Set.eq_univ_iff_forall.mpr fun u => ?_
      have hu := hsfin (Set.mem_univ u)
      simp only [Set.mem_iUnion, exists_prop] at hu
      obtain ⟨V, hVmem, x, hxV, hgx⟩ := hu
      refine Set.mem_iUnion.mpr ⟨⟨V, hVmem⟩, ?_⟩
      refine ⟨(Scheme.isoSpec (V : π.U.Opens)).hom ⟨x, hxV⟩, ?_⟩
      simp only [Scheme.Hom.comp_apply]
      have hinv : (Scheme.isoSpec (V : π.U.Opens)).inv
          ((Scheme.isoSpec (V : π.U.Opens)).hom ⟨x, hxV⟩) = ⟨x, hxV⟩ := by
        rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
        rfl
      rw [hinv]
      exact hgx
    rw [hφ_eq]
    infer_instance
  have hφAppFF : φsch.appTop.hom.FaithfullyFlat :=
    (AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine φsch).mp
      ⟨hφFlat, hφSurj⟩
  let Wobject : AlgebraicSpaceEtaleObject (schemeStack p.U).toSchPseudofunctor :=
    schemeEtaleObj p.U eW
  have hWaff : IsAffineEtaleObject Wobject := by
    rw [isAffineEtaleObject_iff]
    exact ⟨Wsch, inferInstance, ⟨Iso.refl _⟩⟩
  let Wchart : AffineEtaleChart (schemeStack p.U) :=
    { object := Wobject
      U := Wsch
      chart := Iso.refl (AlgSpace.ofScheme.obj Wsch)
      A := Pring
      specIso := Iso.refl Wsch }
  let q : yoneda.obj Wsch ⟶ Rrep.space := yoneda.map j' ≫ π.a
  have hqbase : yoneda.preimage (q ≫ Rrep.toBase) = φsch := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    simp only [q, φsch, g, yoneda.map_comp, yoneda.map_preimage, Category.assoc]
  have hqsrc : yoneda.preimage (q ≫ Rrep.toSource) = eW := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    simp only [q, eW, eR, yoneda.map_comp, yoneda.map_preimage, Category.assoc]
  obtain ⟨r, hr, ⟨iso0⟩⟩ := diagonal_chart_cover_factor_iso Rrep q
  subst r
  let φ : Wobject.V ⟶ U.object.V := AlgSpace.ofScheme.map φsch ≫ U.chart.inv
  have hqsrcMap : q ≫ Rrep.toSource = yoneda.map eW := by
    rw [← yoneda.map_preimage (q ≫ Rrep.toSource), hqsrc]
  have hφhom : φ.hom = (yoneda.map φsch) ≫ U.chart.inv.hom := rfl
  have hWv : Wobject.v =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eW) :
        (ofAlgSpace Wobject.V).toSchPseudofunctor.StrongTrans
          (schemeStack p.U).toSchPseudofunctor) := rfl
  have hIso : Nonempty
      (@CategoryTheory.Iso
        ((ofAlgSpace Wobject.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (Bicategory.homCategory _ _)
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ.hom) U.object.v)
        (Pseudofunctor.StrongTrans.vcomp Wobject.v p.map)) := by
    let efactor : HodgeAtoms.Stack.ofPresheafHom φ.hom ≅
        Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φsch))
          (HodgeAtoms.Stack.ofPresheafHom U.chart.inv.hom) := by
      rw [show φ.hom = (yoneda.map φsch) ≫ U.chart.inv.hom from hφhom]
      exact CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map φsch) U.chart.inv.hom
    let e1 : Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ.hom) U.object.v ≅
        Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φsch))
            (HodgeAtoms.Stack.ofPresheafHom U.chart.inv.hom)) U.object.v :=
      Bicategory.whiskerRightIso efactor U.object.v
    let e2 : Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φsch))
            (HodgeAtoms.Stack.ofPresheafHom U.chart.inv.hom)) U.object.v ≅
        Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φsch)) t :=
      eqToIso (HodgeAtoms.Stack.strongTrans_vcomp_assoc _ _ _)
    let ediag0 : Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (yoneda.preimage (q ≫ Rrep.toBase)))) t ≅
        Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (q ≫ Rrep.toSource)) p.map :=
      iso0
    have hbasepre : yoneda.preimage (q ≫ Rrep.toBase) = φsch := hqbase
    let ediag : Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φsch)) t ≅
        Pseudofunctor.StrongTrans.vcomp Wobject.v p.map := by
      have h1 : Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φsch)) t ≅
          Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (q ≫ Rrep.toSource)) p.map := by
        simpa only [hbasepre] using ediag0
      refine h1.trans ?_
      have hAs : (HodgeAtoms.Stack.ofPresheafHom (q ≫ Rrep.toSource) :
          (schemeStack Wsch).toSchPseudofunctor.StrongTrans (schemeStack p.U).toSchPseudofunctor) =
          Wobject.v := by
        rw [hqsrcMap]
        exact hWv.symm
      exact eqToIso (congrArg (fun f =>
        Pseudofunctor.StrongTrans.vcomp f p.map) hAs)
    exact ⟨e1.trans (e2.trans ediag)⟩
  let s : (sectionPairPresheaf p.map U.object hX hY).obj (op Wobject) :=
    ⟨φ, Classical.choice hIso⟩
  let R :=
    (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object)
  let A :=
    (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op Wobject)
  let chartHomR : globalFunctions U.object.V.obj →+* R :=
    { toFun := fun g => chartRingSection X U.object g
      map_one' := by
        rw [chartRingSection_eq]
        exact map_one (f := _)
      map_mul' := fun a b => by
        rw [chartRingSection_eq, chartRingSection_eq, chartRingSection_eq]
        exact map_mul (f := _) a b
      map_zero' := by
        rw [chartRingSection_eq]
        exact map_zero (f := _)
      map_add' := fun a b => by
        rw [chartRingSection_eq, chartRingSection_eq, chartRingSection_eq]
        exact map_add (f := _) a b }
  have hchartHomR_apply (g : globalFunctions U.object.V.obj) :
      chartHomR g = chartRingSection X U.object g := rfl
  have hchartHomR_bij : Function.Bijective chartHomR :=
    (congrArg Function.Bijective
      (funext fun g => hchartHomR_apply g)).mpr (chartRingSection_bijective X U.object)
  let eRring : globalFunctions U.object.V.obj ≃+* R :=
    RingEquiv.ofBijective chartHomR hchartHomR_bij
  let chartHomA : globalFunctions Wobject.V.obj →+* A :=
    { toFun := fun g => chartRingSection (schemeStack p.U) Wobject g
      map_one' := by
        rw [chartRingSection_eq]
        exact map_one (f := _)
      map_mul' := fun a b => by
        rw [chartRingSection_eq, chartRingSection_eq, chartRingSection_eq]
        exact map_mul (f := _) a b
      map_zero' := by
        rw [chartRingSection_eq]
        exact map_zero (f := _)
      map_add' := fun a b => by
        rw [chartRingSection_eq, chartRingSection_eq, chartRingSection_eq]
        exact map_add (f := _) a b }
  have hchartHomA_apply (g : globalFunctions Wobject.V.obj) :
      chartHomA g = chartRingSection (schemeStack p.U) Wobject g := rfl
  have hchartHomA_bij : Function.Bijective chartHomA :=
    (congrArg Function.Bijective
      (funext fun g => hchartHomA_apply g)).mpr
        (chartRingSection_bijective (schemeStack p.U) Wobject)
  let eAring : globalFunctions Wobject.V.obj ≃+* A :=
    RingEquiv.ofBijective chartHomA hchartHomA_bij
  let κ : R →+* A :=
    eAring.toRingHom.comp ((globalFunctionsMap s.1.hom).comp eRring.symm.toRingHom)
  let eChart : globalFunctions U.object.V.obj ≃+*
      globalFunctions (AlgSpace.ofScheme.obj U.U).obj :=
    { toFun := globalFunctionsMap U.chart.inv.hom
      invFun := globalFunctionsMap U.chart.hom.hom
      map_mul' := (globalFunctionsMap U.chart.inv.hom).map_mul
      map_add' := (globalFunctionsMap U.chart.inv.hom).map_add
      left_inv := fun x => by
        rw [globalFunctionsMap_comp_apply]
        have hcomp : U.chart.hom.hom ≫ U.chart.inv.hom = 𝟙 U.object.V.obj :=
          congrArg (fun f => f.hom) U.chart.hom_inv_id
        rw [hcomp, globalFunctionsMap_id_apply]
      right_inv := fun y => by
        rw [globalFunctionsMap_comp_apply]
        have hcomp : U.chart.inv.hom ≫ U.chart.hom.hom =
            𝟙 (AlgSpace.ofScheme.obj U.U).obj :=
          congrArg (fun f => f.hom) U.chart.inv_hom_id
        rw [hcomp, globalFunctionsMap_id_apply] }
  let eEvalU : globalFunctions (yoneda.obj U.U) ≃+* Γ(U.U, ⊤) :=
    representedGlobalSectionsEvaluation U.U
  let eEvalW : globalFunctions (yoneda.obj Wsch) ≃+* Γ(Wsch, ⊤) :=
    representedGlobalSectionsEvaluation Wsch
  let θ : Γ(U.U, ⊤) ≃+* globalFunctions U.object.V.obj := (eChart.trans eEvalU).symm
  let θ' : Γ(Wchart.U, ⊤) ≃+* globalFunctions Wchart.object.V.obj := eEvalW.symm
  have ha : ∀ r : Γ(U.U, ⊤),
      globalFunctionsMap s.1.hom (θ r) = θ' (φsch.appTop.hom r) := by
    intro r
    let t0 : globalFunctions (yoneda.obj U.U) := eEvalU.symm r
    have hchart_cancel : globalFunctionsMap U.chart.inv.hom (θ r) = t0 := by
      change eChart (eChart.symm t0) = t0
      exact eChart.apply_symm_apply t0
    have hmap := representedGlobalSectionsEvaluation_map U.U Wsch φsch t0
    have heval : eEvalU t0 = r := eEvalU.apply_symm_apply r
    calc globalFunctionsMap s.1.hom (θ r)
        = globalFunctionsMap ((yoneda.map φsch) ≫ U.chart.inv.hom) (θ r) := rfl
      _ = globalFunctionsMap (yoneda.map φsch) (globalFunctionsMap U.chart.inv.hom (θ r)) :=
          (globalFunctionsMap_comp_apply _ _ _).symm
      _ = globalFunctionsMap (yoneda.map φsch) t0 :=
          congrArg (globalFunctionsMap (yoneda.map φsch)) hchart_cancel
      _ = eEvalW.symm (eEvalW (globalFunctionsMap (yoneda.map φsch) t0)) :=
          (eEvalW.symm_apply_apply _).symm
      _ = eEvalW.symm (φsch.appTop.hom (eEvalU t0)) :=
          congrArg eEvalW.symm hmap.symm
      _ = θ' (φsch.appTop.hom r) := by rw [heval]; rfl
  have hκFF : κ.FaithfullyFlat := by
    let eLeft : R ≃+* Γ(U.U, ⊤) := eRring.symm.trans (eChart.trans eEvalU)
    let eRight : Γ(Wsch, ⊤) ≃+* A := eEvalW.symm.trans eAring
    have hκ_eq : κ = eRight.toRingHom.comp (φsch.appTop.hom.comp eLeft.toRingHom) := by
      ext r
      dsimp only [κ, eRight, eLeft, eChart, eEvalU, eEvalW]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
      change eAring (globalFunctionsMap ((yoneda.map φsch) ≫ U.chart.inv.hom) (eRring.symm r)) =
        eAring ((representedGlobalSectionsEvaluation Wsch).symm
          (φsch.appTop.hom (representedGlobalSectionsEvaluation U.U
            (globalFunctionsMap U.chart.inv.hom (eRring.symm r)))))
      have hmap := representedGlobalSectionsEvaluation_map U.U Wsch φsch
        (globalFunctionsMap U.chart.inv.hom (eRring.symm r))
      rw [hmap, RingEquiv.symm_apply_apply, ← globalFunctionsMap_comp_apply]
      rfl
    have hcomp1 : (φsch.appTop.hom.comp eLeft.toRingHom).FaithfullyFlat := by
      let _ : Algebra R Γ(U.U, ⊤) := eLeft.toRingHom.toAlgebra
      let _ : Algebra Γ(U.U, ⊤) Γ(Wsch, ⊤) := φsch.appTop.hom.toAlgebra
      let _ : Algebra R Γ(Wsch, ⊤) := (φsch.appTop.hom.comp eLeft.toRingHom).toAlgebra
      have _ : IsScalarTower R Γ(U.U, ⊤) Γ(Wsch, ⊤) :=
        ⟨fun r₁ r₂ r₃ => by
          change φsch.appTop.hom (eLeft r₁ * r₂) * r₃ =
            φsch.appTop.hom (eLeft r₁) * (φsch.appTop.hom r₂ * r₃)
          rw [map_mul, mul_assoc]⟩
      have _ : Module.FaithfullyFlat R Γ(U.U, ⊤) :=
        (RingHom.faithfullyFlat_algebraMap_iff (R := R) (S := Γ(U.U, ⊤))).mp
          (by
            simpa [RingHom.algebraMap_toAlgebra] using
              RingHom.FaithfullyFlat.of_bijective (f := eLeft.toRingHom) eLeft.bijective)
      have _ : Module.FaithfullyFlat Γ(U.U, ⊤) Γ(Wsch, ⊤) :=
        (RingHom.faithfullyFlat_algebraMap_iff (R := Γ(U.U, ⊤)) (S := Γ(Wsch, ⊤))).mp
          (by simpa [RingHom.algebraMap_toAlgebra] using hφAppFF)
      have htrans1 : Module.FaithfullyFlat R Γ(Wsch, ⊤) :=
        Module.FaithfullyFlat.trans R Γ(U.U, ⊤) Γ(Wsch, ⊤)
      exact (RingHom.faithfullyFlat_algebraMap_iff (R := R) (S := Γ(Wsch, ⊤))).mpr htrans1
    rw [hκ_eq]
    let f1 : R →+* Γ(Wsch, ⊤) := φsch.appTop.hom.comp eLeft.toRingHom
    let _ : Algebra R Γ(Wsch, ⊤) := f1.toAlgebra
    let _ : Algebra Γ(Wsch, ⊤) A := eRight.toRingHom.toAlgebra
    let _ : Algebra R A := (eRight.toRingHom.comp f1).toAlgebra
    have _ : IsScalarTower R Γ(Wsch, ⊤) A :=
      ⟨fun r₁ r₂ r₃ => by
        change eRight (f1 r₁ * r₂) * r₃ = eRight (f1 r₁) * (eRight r₂ * r₃)
        rw [map_mul, mul_assoc]⟩
    have _ : Module.FaithfullyFlat R Γ(Wsch, ⊤) :=
      (RingHom.faithfullyFlat_algebraMap_iff (R := R) (S := Γ(Wsch, ⊤))).mp
        (by simpa [RingHom.algebraMap_toAlgebra, f1] using hcomp1)
    have _ : Module.FaithfullyFlat Γ(Wsch, ⊤) A :=
      (RingHom.faithfullyFlat_algebraMap_iff (R := Γ(Wsch, ⊤)) (S := A)).mp
        (by
          simpa [RingHom.algebraMap_toAlgebra] using
            RingHom.FaithfullyFlat.of_bijective (f := eRight.toRingHom) eRight.bijective)
    have htrans2 : Module.FaithfullyFlat R A :=
      Module.FaithfullyFlat.trans R Γ(Wsch, ⊤) A
    exact (RingHom.faithfullyFlat_algebraMap_iff (R := R) (S := A)).mpr htrans2
  exact ⟨Wchart, hWaff, s, eRring, eAring, θ, θ', φsch.appTop.hom,
    fun _ => rfl, fun _ => rfl, ha, hκFF⟩

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
private theorem affineAtlasBaseChange_moduleEquiv
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (p : SmoothAtlas X.toSchPseudofunctor)
    (U : AffineEtaleChart X)
    (W : AffineEtaleChart (schemeStack p.U))
    (hWaff : IsAffineEtaleObject W.object)
    (s : (sectionPairPresheaf p.map U.object hX (schemeStack_isDeligneMumford p.U)).obj (op W.object))
    (eRring : globalFunctions U.object.V.obj ≃+*
      (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object))
    (eAring : globalFunctions W.object.V.obj ≃+*
      (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object))
    (θ : Γ(U.U, ⊤) ≃+* globalFunctions U.object.V.obj)
    (θ' : Γ(W.U, ⊤) ≃+* globalFunctions W.object.V.obj)
    (a : Γ(U.U, ⊤) →+* Γ(W.U, ⊤))
    (heR : ∀ g, eRring g = chartRingSection X U.object g)
    (heA : ∀ g, eAring g = chartRingSection (schemeStack p.U) W.object g)
    (ha : ∀ r, globalFunctionsMap s.1.hom (θ r) = θ' (a r))
    [Algebra ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object))
      ((structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object))]
    (hAlg : ∀ g : globalFunctions U.object.V.obj,
      algebraMap ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object))
        ((structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object))
        (eRring g) = eAring (globalFunctionsMap s.1.hom g))
    (M : DifferentialStackModules X)
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M) :
    let hY : IsDeligneMumford (schemeStack p.U) := schemeStack_isDeligneMumford p.U
    let R := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object)
    let A := (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object)
    let P := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p.map hX hY)
    ∃ (e : (P.obj M).val.obj (op W.object) ≃ₗ[A]
          ((A : Type 1) ⊗[R] M.val.obj (op U.object)))
      (T : ((A : Type 1) ⊗[R] M.val.obj (op U.object)) →ₗ[A]
          (P.obj M).val.obj (op W.object)),
      (∀ m, e (etaleSectionPullbackPub p.map hX hY M U.object W.object s m) =
        TensorProduct.tmul R (1 : A) m) ∧
      (∀ (c : A) (m : M.val.obj (op U.object)),
        T (TensorProduct.tmul R c m) =
          c • etaleSectionPullbackPub p.map hX hY M U.object W.object s m) ∧
      (∀ y, e (T y) = y) ∧
      (∀ z, T (e z) = z) := by
  classical
  dsimp only
  let hY : IsDeligneMumford (schemeStack p.U) := schemeStack_isDeligneMumford p.U
  have _ : IsAffine U.U := IsAffine.of_isIso U.specIso.hom
  have hUaff : IsAffineEtaleObject U.object :=
    (isAffineEtaleObject_iff U.object).mpr ⟨U.U, inferInstance, ⟨U.chart⟩⟩
  let R := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object)
  let A := (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object)
  let P := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism p.map hX hY)
  let MM := M.val.obj (op U.object)
  let N := (P.obj M).val.obj (op W.object)
  let Q := (A : Type 1) ⊗[R] MM
  let eR0 : Γ(U.U, ⊤) ≃+* R := θ.trans eRring
  let eA0 : Γ(W.U, ⊤) ≃+* A := θ'.trans eAring
  let _ : Module Γ(U.U, ⊤) MM := Module.compHom MM eR0.toRingHom
  let _ : Module Γ(W.U, ⊤) N := Module.compHom N eA0.toRingHom
  let _ : Module Γ(W.U, ⊤) Q := Module.compHom Q eA0.toRingHom
  have hExt :=
    chartPullback_extensionOfScalars p.map hX hY M hM U.object hUaff W.object hWaff s
      θ θ' a ha
      (fun r n => by
        change eRring (θ r) • n = chartRingSection X U.object (θ r) • n
        rw [heR (θ r)])
      (fun r w => by
        change eAring (θ' r) • w = chartRingSection (schemeStack p.U) W.object (θ' r) • w
        rw [heA (θ' r)])
  let g0 : MM → Q := fun x => TensorProduct.tmul R (1 : A) x
  have hg0_add : ∀ x y, g0 (x + y) = g0 x + g0 y := by
    intro x y
    exact TensorProduct.tmul_add (1 : A) x y
  have hg0_smul : ∀ (r : Γ(U.U, ⊤)) (x : MM),
      g0 (r • x) = a r • g0 x := by
    intro r x
    dsimp only [g0]
    change TensorProduct.tmul R (1 : A) (eRring (θ r) • x) =
      eAring (θ' (a r)) • TensorProduct.tmul R (1 : A) x
    rw [← ha r, ← hAlg (θ r)]
    rw [← TensorProduct.smul_tmul (r := eRring (θ r)) (m := (1 : A)) (n := x)]
    rw [TensorProduct.tmul_eq_smul_one_tmul]
    rw [Algebra.smul_def, mul_one]
  obtain ⟨eMap, ⟨heMap_add, heMap_smul, heMap_pull⟩, _⟩ :=
    hExt.2.2 Q g0 hg0_add hg0_smul
  let _ : Module R N := Module.compHom N (algebraMap R A)
  have _ : IsScalarTower R A N :=
    ⟨fun r c x => by
      rw [Algebra.smul_def]
      change (algebraMap R A r * c) • x = algebraMap R A r • (c • x)
      rw [smul_smul]⟩
  let pull : MM → N := fun x =>
    etaleSectionPullbackPub p.map hX hY M U.object W.object s x
  have hpull_add : ∀ x y, pull (x + y) = pull x + pull y := hExt.1
  have hpull_hsmul : ∀ (r : Γ(U.U, ⊤)) (x : MM),
      pull (r • x) = a r • pull x := hExt.2.1
  have hpull_R_smul : ∀ (r : R) (x : MM), pull (r • x) = r • pull x := by
    intro r x
    let r₀ : Γ(U.U, ⊤) := eR0.symm r
    have hr₀ : eR0 r₀ = r := eR0.apply_symm_apply r
    calc pull (r • x)
        = pull (r₀ • x) := by
          change pull (r • x) = pull (eR0 r₀ • x)
          rw [hr₀]
      _ = a r₀ • pull x := hpull_hsmul r₀ x
      _ = eAring (θ' (a r₀)) • pull x := rfl
      _ = eAring (globalFunctionsMap s.1.hom (θ r₀)) • pull x := by rw [← ha r₀]
      _ = algebraMap R A (eRring (θ r₀)) • pull x := by rw [← hAlg (θ r₀)]
      _ = algebraMap R A r • pull x := by
        change algebraMap R A (eR0 r₀) • pull x = _
        rw [hr₀]
      _ = r • pull x := rfl
  let fT : A →ₗ[A] (MM →ₗ[R] N) :=
    { toFun := fun c =>
        { toFun := fun x => c • pull x
          map_add' := fun x y => by
            rw [hpull_add, smul_add]
          map_smul' := fun r x => by
            rw [hpull_R_smul]
            change c • (algebraMap R A r • pull x) = algebraMap R A r • (c • pull x)
            rw [smul_smul, smul_smul, mul_comm c (algebraMap R A r)] }
      map_add' := fun c₁ c₂ => by
        ext x
        change (c₁ + c₂) • pull x = c₁ • pull x + c₂ • pull x
        rw [add_smul]
      map_smul' := fun c₁ c₂ => by
        ext x
        change (c₁ * c₂) • pull x = c₁ • (c₂ • pull x)
        rw [smul_smul] }
  let T : Q →ₗ[A] N := TensorProduct.AlgebraTensorModule.lift fT
  have hT_tmul (c : A) (x : MM) : T (TensorProduct.tmul R c x) = c • pull x :=
    TensorProduct.AlgebraTensorModule.lift_tmul fT c x
  let eMapLM : N →ₗ[A] Q :=
    { toFun := eMap
      map_add' := heMap_add
      map_smul' := fun c z => by
        let h₀ : Γ(W.U, ⊤) := eA0.symm c
        have hh₀ : eA0 h₀ = c := eA0.apply_symm_apply c
        have hsm := heMap_smul h₀ z
        calc eMap (c • z)
            = eMap (h₀ • z) := by
              change eMap (c • z) = eMap (eA0 h₀ • z)
              rw [hh₀]
          _ = h₀ • eMap z := hsm
          _ = c • eMap z := by
            change eA0 h₀ • eMap z = c • eMap z
            rw [hh₀] }
  have hright : eMapLM.comp T = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.ext (fun c x => ?_)
    change eMapLM (T (TensorProduct.tmul R c x)) =
      TensorProduct.tmul R c x
    rw [hT_tmul, map_smul]
    dsimp only [eMapLM, g0]
    change c • eMap (pull x) = TensorProduct.tmul R c x
    rw [show eMap (pull x) = TensorProduct.tmul R (1 : A) x from heMap_pull x]
    exact (TensorProduct.tmul_eq_smul_one_tmul c x).symm
  obtain ⟨u, _, hu_uniq⟩ := hExt.2.2 N pull hpull_add hpull_hsmul
  have hidP : (fun z : N => z) = u := by
    refine hu_uniq (fun z : N => z) ?_
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have hcompP : (fun z : N => T (eMapLM z)) = u := by
    refine hu_uniq (fun z : N => T (eMapLM z)) ?_
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      change T (eMapLM (x + y)) = T (eMapLM x) + T (eMapLM y)
      rw [eMapLM.map_add, T.map_add]
    · intro h₀ z
      change T (eMapLM (eA0 h₀ • z)) = eA0 h₀ • T (eMapLM z)
      rw [eMapLM.map_smul, T.map_smul]
    · intro m
      change T (eMap (pull m)) = pull m
      rw [heMap_pull]
      change T (TensorProduct.tmul R (1 : A) m) = pull m
      rw [hT_tmul, one_smul]
  have hleft : T.comp eMapLM = LinearMap.id := by
    apply LinearMap.ext
    intro z
    have hfun : (fun z : N => T (eMapLM z)) = (fun z : N => z) := by
      rw [hcompP, ← hidP]
    exact congrFun hfun z
  let eLM : N ≃ₗ[A] Q :=
    { toLinearMap := eMapLM
      invFun := T
      left_inv := fun z => by
        have h := congrFun (congrArg DFunLike.coe hleft) z
        exact h
      right_inv := fun y => by
        have h := congrFun (congrArg DFunLike.coe hright) y
        exact h }
  refine ⟨eLM, T, heMap_pull, hT_tmul, ?_, ?_⟩
  · intro y
    change eMapLM (T y) = y
    exact congrFun (congrArg DFunLike.coe hright) y
  · intro z
    change T (eMapLM z) = z
    exact congrFun (congrArg DFunLike.coe hleft) z

private theorem baseChange_naturality_eq
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module A N₁]
    [AddCommGroup N₂] [Module A N₂]
    (e₂ : N₂ ≃ₗ[A] A ⊗[R] M₂)
    (T₁ : A ⊗[R] M₁ →ₗ[A] N₁)
    (T₂ : A ⊗[R] M₂ →ₗ[A] N₂)
    (p₁ : M₁ → N₁) (p₂ : M₂ → N₂)
    (uM : M₁ →ₗ[R] M₂) (uN : N₁ →ₗ[A] N₂)
    (hT₁ : ∀ a m, T₁ (TensorProduct.tmul R a m) = a • p₁ m)
    (hT₂ : ∀ a m, T₂ (TensorProduct.tmul R a m) = a • p₂ m)
    (hnat : ∀ m, p₂ (uM m) = uN (p₁ m))
    (he₂ : ∀ y, e₂ (T₂ y) = y)
    (y : A ⊗[R] M₁) (t : N₁) (ht : T₁ y = t) :
    uM.baseChange A y = e₂ (uN t) := by
  let _ : Module R N₂ := Module.compHom N₂ (algebraMap R A)
  have _ : IsScalarTower R A N₂ :=
    ⟨fun r a x => by
      rw [Algebra.smul_def]
      change (algebraMap R A r * a) • x = algebraMap R A r • (a • x)
      rw [smul_smul]⟩
  have hTnat : T₂.comp (uM.baseChange A) = uN.comp T₁ := by
    refine TensorProduct.AlgebraTensorModule.ext (fun a m => ?_)
    change T₂ ((uM.baseChange A) (TensorProduct.tmul R a m)) =
      uN (T₁ (TensorProduct.tmul R a m))
    rw [LinearMap.baseChange_tmul, hT₂, hT₁, uN.map_smul, hnat]
  have h1 : T₂ (uM.baseChange A y) = uN t := by
    have h := congrFun (congrArg DFunLike.coe hTnat) y
    change T₂ (uM.baseChange A y) = uN (T₁ y) at h
    rw [ht] at h
    exact h
  rw [← h1, he₂]

private theorem affineAtlasBaseChange_of_functor_eq
    {X : StackInGroupoids.{0}}
    (p : SmoothAtlas X.toSchPseudofunctor)
    (Z : DifferentialStackModules X)
    (U : AffineEtaleChart X)
    (P₁ P₂ : DifferentialStackModules X ⥤ DifferentialStackModules (schemeStack p.U))
    (hP : P₁ = P₂)
    (h :
      let R := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object)
      ∃ W : AffineEtaleChart (schemeStack p.U),
        let A := (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object)
        ∃ (_ : Algebra R A) (_ : Module.FaithfullyFlat R A)
          (e : (P₂.obj Z).val.obj (op W.object) ≃ₗ[A] A ⊗[R] Z.val.obj (op U.object)),
          ∀ (B : DifferentialStackModules X), SheafOfModules.isFiniteLocallyFree
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) B →
            ∀ (u : B ⟶ Z) t, ∃ y : A ⊗[R] B.val.obj (op U.object),
              (u.val.app (op U.object)).hom.baseChange A y =
                e ((P₂.map u).val.app (op W.object) t)) :
    let R := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object)
    ∃ W : AffineEtaleChart (schemeStack p.U),
      let A := (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object)
      ∃ (_ : Algebra R A) (_ : Module.FaithfullyFlat R A)
        (e : (P₁.obj Z).val.obj (op W.object) ≃ₗ[A] A ⊗[R] Z.val.obj (op U.object)),
        ∀ (B : DifferentialStackModules X), SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) B →
          ∀ (u : B ⟶ Z) t, ∃ y : A ⊗[R] B.val.obj (op U.object),
            (u.val.app (op U.object)).hom.baseChange A y =
              e ((P₁.map u).val.app (op W.object) t) := by
  subst hP
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For a smooth atlas p of a Deligne–Mumford stack, a quasi-coherent module Z and an affine étale chart U of the stack, there exists an affine étale chart W of the atlas whose ring is faithfully flat over the ring of U. On W the pullback of Z has section module given by scalar extension from U, with comparison carrying the image of every map from a vector bundle into the base-changed image. -/
theorem affineAtlasBaseChange {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (p : SmoothAtlas X.toSchPseudofunctor)
    (Z : DifferentialStackModules X)
    (hZ : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z)
    (U : AffineEtaleChart X) :
    let P := dmModulePullback p.map hX (schemeStack_isDeligneMumford p.U)
    let R := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object)
    ∃ W : AffineEtaleChart (schemeStack p.U),
      let A := (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object)
      ∃ (_ : Algebra R A) (_ : Module.FaithfullyFlat R A)
        (e : (P.obj Z).val.obj (op W.object) ≃ₗ[A] A ⊗[R] Z.val.obj (op U.object)),
        ∀ (B : DifferentialStackModules X), SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) B →
          ∀ (u : B ⟶ Z) t, ∃ y : A ⊗[R] B.val.obj (op U.object),
            (u.val.app (op U.object)).hom.baseChange A y =
              e ((P.map u).val.app (op W.object) t) := by
  classical
  let hY : IsDeligneMumford (schemeStack p.U) := schemeStack_isDeligneMumford p.U
  let P := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism p.map hX hY)
  refine affineAtlasBaseChange_of_functor_eq p Z U
    (dmModulePullback p.map hX hY) P (dmModulePullback_def p.map hX hY) ?_
  dsimp only
  let R := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object)
  obtain ⟨W, hWaff, s, eRring, eAring, θ, θ', a, heR, heA, ha, hκFF⟩ :=
    exists_faithfullyFlat_affineAtlasChart hX p U
  let A := (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object)
  let κ : R →+* A :=
    eAring.toRingHom.comp ((globalFunctionsMap s.1.hom).comp eRring.symm.toRingHom)
  let _ : Algebra R A := κ.toAlgebra
  have hAlg : ∀ g : globalFunctions U.object.V.obj,
      algebraMap R A (eRring g) = eAring (globalFunctionsMap s.1.hom g) := by
    intro g
    change κ (eRring g) = eAring (globalFunctionsMap s.1.hom g)
    dsimp only [κ]
    rw [RingHom.comp_apply, RingHom.comp_apply]
    change eAring (globalFunctionsMap s.1.hom (eRring.symm (eRring g))) =
      eAring (globalFunctionsMap s.1.hom g)
    rw [eRring.symm_apply_apply]
  have hFF : Module.FaithfullyFlat R A :=
    (RingHom.faithfullyFlat_algebraMap_iff (R := R) (S := A)).mp hκFF
  obtain ⟨eZ, TZ, -, hTZ_tmul, heZ_right, -⟩ :=
    affineAtlasBaseChange_moduleEquiv hX p U W hWaff s eRring eAring θ θ' a heR heA ha hAlg Z hZ
  refine ⟨W, ?_⟩
  refine ⟨‹Algebra R A›, ?_⟩
  refine ⟨hFF, ?_⟩
  refine ⟨eZ, ?_⟩
  intro B hB u t
  have _ : B.IsFinitePresentation := hB.2
  have hBqc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) B := inferInstance
  obtain ⟨eB, TB, -, hTB_tmul, -, hTB_left⟩ :=
    affineAtlasBaseChange_moduleEquiv hX p U W hWaff s eRring eAring θ θ' a heR heA ha hAlg B hBqc
  refine ⟨eB t, ?_⟩
  exact baseChange_naturality_eq eZ TB TZ
    (etaleSectionPullbackPub p.map hX hY B U.object W.object s)
    (etaleSectionPullbackPub p.map hX hY Z U.object W.object s)
    (u.val.app (op U.object)).hom
    ((P.map u).val.app (op W.object)).hom
    hTB_tmul hTZ_tmul
    (etaleSectionPullbackPub_naturality_pub p.map hX hY u U.object W.object s)
    heZ_right (eB t) t (hTB_left t)

end HodgeAtoms
