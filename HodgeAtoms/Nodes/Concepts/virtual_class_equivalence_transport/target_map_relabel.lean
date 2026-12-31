module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.is_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.universal_curve_relabel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_forgetful_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.site_instances
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling_base
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.obj
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.inv.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.target_map_relabel_point

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] stableMapObjectProperty_isClosed

/-- If `F` is the target map of a family of stable maps with its markings permuted by `σ`, then
`F` after the map of universal curves that permutes the markings is the target map of the family
itself. -/
theorem exists_isMixedStableMapTargetMap_relabel {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) {M : SchPseudofunctor.{0}}
    (hP : ∀ (T : LocallyDiscrete (Over B)ᵒᵖ) (η : (markedMapSlicePseudofunctor Y.hom n).obj T),
      (stableMapObjectProperty Y.hom n).prop T η →
        (stableMapObjectProperty Y.hom n).prop T
          ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (Φ : M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n) :
    let R : stableMapSlicePseudofunctor Y.hom n ⟶ stableMapSlicePseudofunctor Y.hom n :=
      markedMapReindexSlice Y.hom n (stableMapObjectProperty Y.hom n) σ hP
    let i₀ := (Over.forget B).op.toPseudofunctor.whiskerLeft (markedCurveStackReindex.{0} n σ)
    let c₀ := (Over.forget B).op.toPseudofunctor.whiskerLeft (curvePseudofunctorReindex.{0} n σ)
    let s := sliceExtensionMap p₀
    let q := sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
    ∀ F : (TauCeti.Stack.twoFiberProduct ((Φ ≫ sliceExtensionMap R) ≫ s) q) ⟶
        (schemeStack Y.left).toSchPseudofunctor,
      IsMixedStableMapTargetMap Y n (Φ ≫ sliceExtensionMap R) p₀ mp F →
      ∃ (e : 𝟙 M ≫ (Φ ≫ sliceExtensionMap R) ≫ s ≅ (Φ ≫ s) ≫ sliceExtensionMap i₀)
        (d : sliceExtensionMap c₀ ≫ q ≅ q ≫ sliceExtensionMap i₀),
        IsMixedStableMapTargetMap Y n Φ p₀ mp
          (twoFiberProductCubeMap ((Φ ≫ sliceExtensionMap R) ≫ s) q (Φ ≫ s) q (𝟙 M)
            (sliceExtensionMap c₀) (sliceExtensionMap i₀) e d ≫ F) := by
  dsimp only
  intro F hF
  let R : stableMapSlicePseudofunctor Y.hom n ⟶ stableMapSlicePseudofunctor Y.hom n :=
    markedMapReindexSlice Y.hom n (stableMapObjectProperty Y.hom n) σ hP
  let i₀ : prestableCurveStack n B ⟶ prestableCurveStack n B :=
    (Over.forget B).op.toPseudofunctor.whiskerLeft (markedCurveStackReindex.{0} n σ)
  let c₀ : (universalPrestableCurve.{0} n).over B ⟶ (universalPrestableCurve.{0} n).over B :=
    (Over.forget B).op.toPseudofunctor.whiskerLeft (curvePseudofunctorReindex.{0} n σ)
  let s : sliceExtension (stableMapSlicePseudofunctor Y.hom n) ⟶
      sliceExtension (prestableCurveStack n B) :=
    sliceExtensionMap p₀
  let q : sliceExtension ((universalPrestableCurve.{0} n).over B) ⟶
      sliceExtension (prestableCurveStack n B) :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  let P := stableMapObjectProperty Y.hom n
  let q₀ := (universalPrestableCurve.{0} n).projectionOver B
  obtain ⟨e0, he0⟩ := relabelForgetfulSliceWithComponents Y.hom n P σ hP p₀ mp
  let d0 := universalPrestableCurveRelabel_projection_iso.{0} n σ B
  have hBG : ∀ U : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨U⟩) := by
    have hfamG : ∀ x : LocallyDiscrete Scheme.{0}ᵒᵖ,
        IsGroupoid ((markedCurveFamilies.{0} n).obj x) := by
      intro x
      unfold markedCurveFamilies
      dsimp only [Pseudofunctor.ObjectProperty.fullsubcategory]
      let P0 : CategoryTheory.ObjectProperty (Core (MarkedCurveFamily x.as.unop n)) :=
        fun X => X.of.GenusZero
      change IsGroupoid P0.FullSubcategory
      infer_instance
    intro U
    change IsGroupoid ((markedCurveStack.{0} n).obj
      ((Over.forget B).op.toPseudofunctor.obj ⟨U⟩))
    exact shrinkHoms_isGroupoid_of_isGroupoid (markedCurveFamilies.{0} n) _
  let dL : sliceExtensionMap c₀ ≫ q ≅ sliceExtensionMap (c₀ ≫ q₀) :=
    sliceExtensionMap_comp_iso hBG c₀ q₀
  let dR : q ≫ sliceExtensionMap i₀ ≅ sliceExtensionMap (q₀ ≫ i₀) :=
    sliceExtensionMap_comp_iso hBG q₀ i₀
  let d : sliceExtensionMap c₀ ≫ q ≅ q ≫ sliceExtensionMap i₀ :=
    dL ≪≫ sliceExtensionMapIso d0 ≪≫ dR.symm
  let eExt : sliceExtensionMap R ≫ s ≅ s ≫ sliceExtensionMap i₀ :=
    sliceExtensionMap_comp_iso hBG R p₀ ≪≫ sliceExtensionMapIso e0 ≪≫
      (sliceExtensionMap_comp_iso hBG p₀ i₀).symm
  let pR : M ⟶ sliceExtension (prestableCurveStack n B) :=
    (Φ ≫ sliceExtensionMap R) ≫ s
  let e : 𝟙 M ≫ (Φ ≫ sliceExtensionMap R) ≫ s ≅
      (Φ ≫ s) ≫ sliceExtensionMap i₀ :=
    (λ_ pR) ≪≫ (α_ Φ (sliceExtensionMap R) s) ≪≫ whiskerLeftIso Φ eExt ≪≫
      (α_ Φ s (sliceExtensionMap i₀)).symm
  refine ⟨e, d, ?_⟩
  apply IsMixedStableMapTargetMap.intro
  intro T g ξ m e' c α iPoint σPoint
  simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj]
  rw [twoFiberProductCubeMap_obj]
  dsimp only []
  let Rξ : (stableMapSlicePseudofunctor Y.hom n).obj ⟨op (Over.mk g)⟩ :=
    (R.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ
  let c' : ((universalPrestableCurve.{0} n).over B).obj ⟨op (Over.mk g)⟩ :=
    (c₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c
  let Pξ : (prestableCurveStack n B).obj ⟨op (Over.mk g)⟩ :=
    (p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ
  let PR : (prestableCurveStack n B).obj ⟨op (Over.mk g)⟩ :=
    (p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj Rξ
  let Qc : (prestableCurveStack n B).obj ⟨op (Over.mk g)⟩ :=
    (q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c
  let Qc' : (prestableCurveStack n B).obj ⟨op (Over.mk g)⟩ :=
    (q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c'
  let e0ξ : (p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj Rξ ≅
      (i₀.app ⟨op (Over.mk g)⟩).toFunctor.obj
        ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) :=
    (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp e0 ⟨op (Over.mk g)⟩)).app ξ
  let d0c : (i₀.app ⟨op (Over.mk g)⟩).toFunctor.obj
        ((q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c) ≅
      (q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c' :=
    ((Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp d0 ⟨op (Over.mk g)⟩)).symm).app c
  let α' : (p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj Rξ ≅
      (q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c' :=
    e0ξ ≪≫ (i₀.app ⟨op (Over.mk g)⟩).toFunctor.mapIso α ≪≫ d0c
  let e'' : ((Φ ≫ sliceExtensionMap R).app ⟨op T⟩).toFunctor.obj m ≅
      (inclFibre T g).obj Rξ :=
    ((sliceExtensionMap R).app ⟨op T⟩).toFunctor.mapIso e' ≪≫
      eqToIso (sliceMap_obj_inclFibre_eq R T g ξ)
  let i_hF : (pR.app ⟨op T⟩).toFunctor.obj m ≅
      ((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor.obj ((inclFibre T g).obj c') :=
    ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.mapIso e'' ≪≫
      eqToIso (sliceMap_obj_inclFibre_eq p₀ T g Rξ) ≪≫
      (inclFibre T g).mapIso α' ≪≫
      eqToIso (sliceMap_obj_inclFibre_eq q₀ T g c').symm
  let j : (pR.app ⟨op T⟩).toFunctor.obj
        (((𝟙 M : M ⟶ M).app ⟨op T⟩).toFunctor.obj m) ≅
      ((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor.obj
        (((sliceExtensionMap c₀).app ⟨op T⟩).toFunctor.obj ((inclFibre T g).obj c)) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)).app m ≪≫
      ((sliceExtensionMap i₀).app ⟨op T⟩).toFunctor.mapIso iPoint ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d ⟨op T⟩)).app
        ((inclFibre T g).obj c)).symm
  let pt1 : (TauCeti.Stack.twoFiberProduct pR q).obj ⟨op T⟩ :=
    ⟨((𝟙 M : M ⟶ M).app ⟨op T⟩).toFunctor.obj m,
     ((sliceExtensionMap c₀).app ⟨op T⟩).toFunctor.obj ((inclFibre T g).obj c), j⟩
  let pt2 : (TauCeti.Stack.twoFiberProduct pR q).obj ⟨op T⟩ :=
    ⟨m, (inclFibre T g).obj c', i_hF⟩
  let yF : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).obj ⟨op T⟩ :=
    (inclFibre (F := stableMapSlicePseudofunctor Y.hom n) T g).obj ξ
  let mΦ : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).obj ⟨op T⟩ :=
    (Φ.app ⟨op T⟩).toFunctor.obj m
  let yC : (sliceExtension ((universalPrestableCurve.{0} n).over B)).obj ⟨op T⟩ :=
    (inclFibre (F := (universalPrestableCurve.{0} n).over B) T g).obj c
  have hFapp := hF.apply T g Rξ m e'' c' α'
  have hA : ((𝟙 M : M ⟶ M).app ⟨op T⟩).toFunctor.obj m = m := rfl
  have he_app :
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)).app m =
        (Cat.Hom.toNatIso
          (Pseudofunctor.StrongTrans.isoApp eExt ⟨op T⟩)).app mΦ := by
    apply Iso.ext
    dsimp only [e, eExt, mΦ, pR, s]
    simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom, Iso.symm_hom,
      Bicategory.whiskerLeftIso_hom,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
      Cat.leftUnitor_hom_toNatTrans, Cat.associator_hom_toNatTrans,
      Cat.associator_inv_toNatTrans, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Functor.leftUnitor_hom_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Cat.whiskerLeft_app, Pseudofunctor.StrongTrans.comp_app,
      Cat.Hom.comp_toFunctor, Functor.comp_obj,
      Category.comp_id, Category.id_comp]
    erw [Category.id_comp]
  have hB : ((sliceExtensionMap c₀).app ⟨op T⟩).toFunctor.obj ((inclFibre T g).obj c) =
      (inclFibre T g).obj c' := sliceMap_obj_inclFibre_eq c₀ T g c
  let ptIso : pt1 ≅ pt2 :=
    CategoryTheory.Limits.CategoricalPullback.mkIso (eqToIso hA) (eqToIso hB) (by
      dsimp only [pt1, pt2, j]
      have hAid : (eqToIso hA).hom = 𝟙 _ := rfl
      have hmapid : ((pR.app ⟨op T⟩).toFunctor).map (eqToIso hA).hom =
          𝟙 ((pR.app ⟨op T⟩).toFunctor.obj (((𝟙 M : M ⟶ M).app ⟨op T⟩).toFunctor.obj m)) := by
        rw [hAid]
        exact ((pR.app ⟨op T⟩).toFunctor).map_id _
      rw [hmapid, Category.id_comp]
      let Hq := congrArg (fun z =>
        ((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor.obj z) hB
      have hBmap :
          ((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor.map (eqToIso hB).hom =
            eqToHom Hq := by
        rw [show (eqToIso hB).hom = eqToHom hB from rfl]
        exact CategoryTheory.eqToHom_map
          ((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor hB
      rw [hBmap]
      have hJ_rev :
          j.hom = i_hF.hom ≫ eqToHom Hq.symm := by
        have h_comp1 :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (sliceExtensionMap_comp_iso hBG R p₀) ⟨op T⟩)).app yF).hom =
              eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq R p₀ T g ξ) := by
          simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
            Iso.app_hom, yF]
          exact sliceExtensionMap_comp_iso_hom_app_inclFibre_eq hBG R p₀ T g ξ
        have h_iso0_aux :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (sliceExtensionMapIso e0) ⟨op T⟩)).app yF).hom =
              eqToHom (CategoryTheory.Functor.congr_obj
                  (sliceMap_inclFibre_eq (R ≫ p₀) T g) ξ) ≫
                (inclFibre (F := prestableCurveStack n B) T g).map
                  ((e0.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) ≫
                eqToHom (CategoryTheory.Functor.congr_obj
                  (sliceMap_inclFibre_eq (p₀ ≫ i₀) T g) ξ).symm := by
          simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
            Iso.app_hom, yF]
          exact sliceExtensionMapIso_hom_app_inclFibre e0 T g ξ
        have he0ξ_hom :
            ((e0.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) = e0ξ.hom := by
          simp only [e0ξ, Iso.app_hom, Cat.Hom.toNatIso_hom,
            Pseudofunctor.StrongTrans.isoApp_hom]
        have h_comp2 :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (sliceExtensionMap_comp_iso hBG p₀ i₀).symm ⟨op T⟩)).app yF).hom =
              eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq p₀ i₀ T g ξ).symm := by
          simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
            Iso.symm_hom, Iso.app_hom, yF]
          exact sliceExtensionMap_comp_iso_inv_app_inclFibre_eq hBG p₀ i₀ T g ξ
        have eqtl : ∀ {X Y : (sliceExtension (prestableCurveStack n B)).obj ⟨op T⟩}
            (h₁ h₂ : X = Y), eqToHom h₁ = eqToHom h₂ := by
          intro X Y h₁ h₂
          rw [Subsingleton.elim h₁ h₂]
        have h_eExt_step :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eExt ⟨op T⟩)).app yF).hom =
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                  (sliceExtensionMap_comp_iso hBG R p₀) ⟨op T⟩)).app yF).hom ≫
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                  (sliceExtensionMapIso e0) ⟨op T⟩)).app yF).hom ≫
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                  (sliceExtensionMap_comp_iso hBG p₀ i₀).symm ⟨op T⟩)).app yF).hom := by
          dsimp only [eExt]
          simp only [Iso.trans_hom, Cat.Hom.toNatIso_hom,
            Pseudofunctor.StrongTrans.isoApp_hom,
            Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Iso.app_hom]
        have h_eExt_y :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eExt ⟨op T⟩)).app yF).hom =
              eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq R p₀ T g ξ) ≫
              eqToHom (sliceMap_obj_inclFibre_eq (R ≫ p₀) T g ξ) ≫
              (inclFibre (F := prestableCurveStack n B) T g).map e0ξ.hom ≫
              eqToHom (sliceMap_obj_inclFibre_eq (p₀ ≫ i₀) T g ξ).symm ≫
              eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq p₀ i₀ T g ξ).symm := by
          rw [h_eExt_step, h_comp1, h_iso0_aux, h_comp2, he0ξ_hom]
          rw [eqtl _ (sliceMap_obj_inclFibre_eq (R ≫ p₀) T g ξ)]
          rw [eqtl _ (sliceMap_obj_inclFibre_eq (p₀ ≫ i₀) T g ξ).symm]
          simp only [Category.assoc]
        have h_nat_e' :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eExt ⟨op T⟩)).app mΦ).hom ≫
                ((sliceExtensionMap i₀).app ⟨op T⟩).toFunctor.map
                  (((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.map e'.hom) =
              ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.map
                  (((sliceExtensionMap R).app ⟨op T⟩).toFunctor.map e'.hom) ≫
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eExt ⟨op T⟩)).app yF).hom := by
          have h := (Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp eExt ⟨op T⟩)).hom.naturality e'.hom
          simpa only [Iso.app_hom, mΦ, yF, s, Pseudofunctor.StrongTrans.comp_app,
            Cat.Hom.comp_toFunctor, Functor.comp_map] using h.symm
        have hiPoint :
            iPoint.hom =
              ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.map e'.hom ≫
                eqToHom (sliceMap_obj_inclFibre_eq p₀ T g ξ) ≫
                (inclFibre (F := prestableCurveStack n B) T g).map α.hom ≫
                eqToHom (sliceMap_obj_inclFibre_eq q₀ T g c).symm := by
          dsimp only [iPoint]
          simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
        have he'' :
            e''.hom =
              ((sliceExtensionMap R).app ⟨op T⟩).toFunctor.map e'.hom ≫
                eqToHom (sliceMap_obj_inclFibre_eq R T g ξ) := by
          dsimp only [e'']
          simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
        have hα' :
            α'.hom = e0ξ.hom ≫
                ((i₀.app ⟨op (Over.mk g)⟩).toFunctor.map α.hom) ≫ d0c.hom := by
          dsimp only [α']
          simp only [Iso.trans_hom, Functor.mapIso_hom]
        have hi_hF :
            i_hF.hom =
              ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.map e''.hom ≫
                eqToHom (sliceMap_obj_inclFibre_eq p₀ T g Rξ) ≫
                (inclFibre (F := prestableCurveStack n B) T g).map α'.hom ≫
                eqToHom (sliceMap_obj_inclFibre_eq q₀ T g c').symm := by
          dsimp only [i_hF]
          simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
        have hd0c_hom :
            ((d0.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app c) = d0c.hom := by
          simp only [d0c, Iso.app_hom, Iso.symm_hom,
            CategoryTheory.Cat.Hom.toNatIso_inv,
            Pseudofunctor.StrongTrans.isoApp_inv]
        have hdL_symm :
            ((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                dL.symm ⟨op T⟩)).app yC).hom =
              eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq c₀ q₀ T g c).symm := by
          simp only [dL, CategoryTheory.Cat.Hom.toNatIso_hom,
            Pseudofunctor.StrongTrans.isoApp_hom, Iso.symm_hom, Iso.app_hom, yC]
          exact sliceExtensionMap_comp_iso_inv_app_inclFibre_eq hBG c₀ q₀ T g c
        have hdR_hom :
            ((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                dR ⟨op T⟩)).app yC).hom =
              eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq q₀ i₀ T g c) := by
          simp only [dR, CategoryTheory.Cat.Hom.toNatIso_hom,
            Pseudofunctor.StrongTrans.isoApp_hom, Iso.app_hom, yC]
          exact sliceExtensionMap_comp_iso_hom_app_inclFibre_eq hBG q₀ i₀ T g c
        have hiso0_inv_aux :
            ((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (sliceExtensionMapIso d0).symm ⟨op T⟩)).app yC).hom =
              eqToHom (CategoryTheory.Functor.congr_obj
                  (sliceMap_inclFibre_eq (q₀ ≫ i₀) T g) c) ≫
                (inclFibre (F := prestableCurveStack n B) T g).map
                  ((d0.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app c) ≫
                eqToHom (CategoryTheory.Functor.congr_obj
                  (sliceMap_inclFibre_eq (c₀ ≫ q₀) T g) c).symm := by
          simp only [CategoryTheory.Cat.Hom.toNatIso_hom,
            Pseudofunctor.StrongTrans.isoApp_hom, Iso.symm_hom, Iso.app_hom, yC]
          exact sliceExtensionMapIso_inv_app_inclFibre d0 T g c
        have hiso0_inv :
            ((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (sliceExtensionMapIso d0).symm ⟨op T⟩)).app yC).hom =
              eqToHom (sliceMap_obj_inclFibre_eq (q₀ ≫ i₀) T g c) ≫
                (inclFibre (F := prestableCurveStack n B) T g).map d0c.hom ≫
                eqToHom (sliceMap_obj_inclFibre_eq (c₀ ≫ q₀) T g c).symm := by
          rw [hiso0_inv_aux, hd0c_hom]
        have h_dsymm_step :
            ((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                d.symm ⟨op T⟩)).app yC).hom =
              ((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                  dR ⟨op T⟩)).app yC).hom ≫
                ((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                  (sliceExtensionMapIso d0).symm ⟨op T⟩)).app yC).hom ≫
                ((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                  dL.symm ⟨op T⟩)).app yC).hom := by
          dsimp only [d, dL, dR]
          simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_hom,
            CategoryTheory.Cat.Hom.toNatIso_hom,
            Pseudofunctor.StrongTrans.isoApp_hom,
            Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Iso.app_hom,
            Category.assoc]
        have hd_factor :
            (((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                d ⟨op T⟩)).app yC).symm).hom =
              ((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                d.symm ⟨op T⟩)).app yC).hom := by
          simp only [Iso.symm_hom, Iso.app_inv, Iso.app_hom,
            CategoryTheory.Cat.Hom.toNatIso_inv, CategoryTheory.Cat.Hom.toNatIso_hom,
            Pseudofunctor.StrongTrans.isoApp_inv, Pseudofunctor.StrongTrans.isoApp_hom,
            Iso.symm_hom]
        have hd_inv_iso :
            ((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                d.symm ⟨op T⟩)).app yC).hom =
              eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq q₀ i₀ T g c) ≫
                eqToHom (sliceMap_obj_inclFibre_eq (q₀ ≫ i₀) T g c) ≫
                (inclFibre (F := prestableCurveStack n B) T g).map d0c.hom ≫
                eqToHom (sliceMap_obj_inclFibre_eq (c₀ ≫ q₀) T g c).symm ≫
                eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq c₀ q₀ T g c).symm := by
          rw [h_dsymm_step, hdR_hom, hiso0_inv, hdL_symm]
          simp only [Category.assoc]
        have eqtl_id {X : (sliceExtension (prestableCurveStack n B)).obj ⟨op T⟩}
            (h : X = X) : eqToHom h = 𝟙 X := by
          rw [eqtl h rfl, eqToHom_refl]
        have h_prefix :
            ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.map
                (eqToHom (sliceMap_obj_inclFibre_eq R T g ξ)) ≫
              eqToHom (sliceMap_obj_inclFibre_eq p₀ T g Rξ) =
            eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq R p₀ T g ξ) ≫
              eqToHom (sliceMap_obj_inclFibre_eq (R ≫ p₀) T g ξ) := by
          simp only [CategoryTheory.eqToHom_map, eqToHom_trans]
        have h_suffix :
            eqToHom (sliceMap_obj_inclFibre_eq q₀ T g c').symm ≫ eqToHom Hq.symm =
              eqToHom (sliceMap_obj_inclFibre_eq (c₀ ≫ q₀) T g c).symm ≫
                eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq c₀ q₀ T g c).symm := by
          simp only [eqToHom_trans]
        have h_prefix_tail :
            ∀ {Y : (sliceExtension (prestableCurveStack n B)).obj ⟨op T⟩}
              (f : (inclFibre (F := prestableCurveStack n B) T g).obj PR ⟶ Y),
              ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.map
                  (eqToHom (sliceMap_obj_inclFibre_eq R T g ξ)) ≫
                eqToHom (sliceMap_obj_inclFibre_eq p₀ T g Rξ) ≫ f =
              eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq R p₀ T g ξ) ≫
                eqToHom (sliceMap_obj_inclFibre_eq (R ≫ p₀) T g ξ) ≫ f := by
          intro Y f
          rw [← Category.assoc, h_prefix, Category.assoc]
        have h_loop1_tail :
            ∀ {Y : (sliceExtension (prestableCurveStack n B)).obj ⟨op T⟩}
              (f : (inclFibre (F := prestableCurveStack n B) T g).obj
                ((i₀.app ⟨op (Over.mk g)⟩).toFunctor.obj Pξ) ⟶ Y),
              eqToHom (sliceMap_obj_inclFibre_eq (p₀ ≫ i₀) T g ξ).symm ≫
                eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq p₀ i₀ T g ξ).symm ≫
                eqToHom (congrArg (fun z => ((sliceExtensionMap i₀).app ⟨op T⟩).toFunctor.obj z)
                  (sliceMap_obj_inclFibre_eq p₀ T g ξ)) ≫
                eqToHom (sliceMap_obj_inclFibre_eq i₀ T g Pξ) ≫ f = f := by
          intro Y f
          simp only [← Category.assoc, eqToHom_trans]
          rw [eqtl_id, Category.id_comp]
        have h_loop2_tail :
            ∀ {Y : (sliceExtension (prestableCurveStack n B)).obj ⟨op T⟩}
              (f : (inclFibre (F := prestableCurveStack n B) T g).obj
                ((i₀.app ⟨op (Over.mk g)⟩).toFunctor.obj Qc) ⟶ Y),
              eqToHom (sliceMap_obj_inclFibre_eq i₀ T g Qc).symm ≫
                eqToHom (congrArg (fun z => ((sliceExtensionMap i₀).app ⟨op T⟩).toFunctor.obj z)
                  (sliceMap_obj_inclFibre_eq q₀ T g c).symm) ≫
                eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq q₀ i₀ T g c) ≫
                eqToHom (sliceMap_obj_inclFibre_eq (q₀ ≫ i₀) T g c) ≫ f = f := by
          intro Y f
          simp only [← Category.assoc, eqToHom_trans]
          rw [eqtl_id, Category.id_comp]
        have hj_exp :
            j.hom =
              ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.map
                  (((sliceExtensionMap R).app ⟨op T⟩).toFunctor.map e'.hom) ≫
                eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq R p₀ T g ξ) ≫
                eqToHom (sliceMap_obj_inclFibre_eq (R ≫ p₀) T g ξ) ≫
                (inclFibre (F := prestableCurveStack n B) T g).map e0ξ.hom ≫
                eqToHom (sliceMap_obj_inclFibre_eq (p₀ ≫ i₀) T g ξ).symm ≫
                eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq p₀ i₀ T g ξ).symm ≫
                eqToHom (congrArg (fun z => ((sliceExtensionMap i₀).app ⟨op T⟩).toFunctor.obj z)
                  (sliceMap_obj_inclFibre_eq p₀ T g ξ)) ≫
                eqToHom (sliceMap_obj_inclFibre_eq i₀ T g Pξ) ≫
                (inclFibre (F := prestableCurveStack n B) T g).map
                  ((i₀.app ⟨op (Over.mk g)⟩).toFunctor.map α.hom) ≫
                eqToHom (sliceMap_obj_inclFibre_eq i₀ T g Qc).symm ≫
                eqToHom (congrArg (fun z => ((sliceExtensionMap i₀).app ⟨op T⟩).toFunctor.obj z)
                  (sliceMap_obj_inclFibre_eq q₀ T g c).symm) ≫
                eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq q₀ i₀ T g c) ≫
                eqToHom (sliceMap_obj_inclFibre_eq (q₀ ≫ i₀) T g c) ≫
                (inclFibre (F := prestableCurveStack n B) T g).map d0c.hom ≫
                eqToHom (sliceMap_obj_inclFibre_eq (c₀ ≫ q₀) T g c).symm ≫
                eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq c₀ q₀ T g c).symm := by
          dsimp only [j, yC]
          simp only [Iso.trans_hom, Functor.mapIso_hom]
          rw [he_app, hiPoint]
          simp only [Functor.map_comp]
          simp only [← Category.assoc]
          rw [h_nat_e', h_eExt_y]
          simp only [CategoryTheory.eqToHom_map]
          rw [sliceExtensionMap_map_inclFibre i₀ T g α.hom]
          rw [hd_factor, hd_inv_iso]
          simp only [Category.assoc]
        rw [hj_exp, hi_hF]
        rw [he'']
        simp only [Functor.map_comp]
        rw [hα']
        simp only [Functor.map_comp]
        simp only [Category.assoc]
        rw [h_prefix_tail]
        rw [h_suffix]
        rw [h_loop1_tail]
        rw [h_loop2_tail]
      rw [hJ_rev]
      rw [Category.assoc]
      have hcomp : eqToHom Hq.symm ≫ eqToHom Hq = 𝟙 _ := by
        rw [eqToHom_trans]
        have hproof : Hq.symm.trans Hq = rfl := Subsingleton.elim _ _
        rw [hproof, eqToHom_refl]
      rw [hcomp, Category.comp_id])
  have hFval : ((F.app ⟨op T⟩).toFunctor.obj pt1).down.as =
      ((F.app ⟨op T⟩).toFunctor.obj pt2).down.as :=
    HodgeAtoms.Cones.schemeStackObj_iso ((F.app ⟨op T⟩).toFunctor.mapIso ptIso)
  change ((F.app ⟨op T⟩).toFunctor.obj pt1).down.as =
    σPoint ≫ ξ.obj.of.obj.map ≫ pullback.fst Y.hom g
  rw [hFval, hFapp]
  exact relabel_target_point_eq Y n σ hP p₀ mp e0 he0 T g ξ c α

end HodgeAtoms.Stack
