module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.is_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.universal_curve_relabel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.forgetful_components.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.universal_curve_relabel.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.api
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.exists_unique

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] stableMapObjectProperty_isClosed

/-- Relabelling the markings of a stable map and a point of the universal prestable curve
preserves the resulting target point in `Y`. -/
theorem relabel_target_point_eq
    {B : Scheme.{0}} (Y : Over B) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (hP : ∀ (T : LocallyDiscrete (Over B)ᵒᵖ) (η : (markedMapSlicePseudofunctor Y.hom n).obj T),
      (stableMapObjectProperty Y.hom n).prop T η →
        (stableMapObjectProperty Y.hom n).prop T
          ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n)
    (e0 : markedMapReindexSlice Y.hom n (stableMapObjectProperty Y.hom n) σ hP ≫ p₀ ≅
      p₀ ≫ UniversalPrestableCurve.restrictMorphism B (markedCurveStackReindex.{0} n σ))
    (he0 : ∀ a (x : (stableMapSlicePseudofunctor Y.hom n).obj a),
      HEq (((markedCurveStackLiftToFamilies n B).app a).toFunctor.map
            (ULift.up ((e0.hom.as.app a).toNatTrans.app x)) ≫
          (((Over.forget B).op.toPseudofunctor.whiskerLeft
            (markedCurveFamiliesReindex.{0} n σ)).app a).toFunctor.map
              ((mp.hom.as.app a).toNatTrans.app x))
        ((mp.hom.as.app a).toNatTrans.app
          (((markedMapReindexSlice Y.hom n (stableMapObjectProperty Y.hom n) σ hP).app a).toFunctor.obj x)))
    (T : Scheme.{0}) (g : T ⟶ B)
    (ξ : (stableMapSlicePseudofunctor Y.hom n).obj ⟨op (Over.mk g)⟩)
    (c : ((universalPrestableCurve.{0} n).over B).obj ⟨op (Over.mk g)⟩)
    (α : (p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ ≅
      (((universalPrestableCurve.{0} n).projectionOver B).app ⟨op (Over.mk g)⟩).toFunctor.obj c) :
    let a : LocallyDiscrete (Over B)ᵒᵖ := ⟨op (Over.mk g)⟩
    let R := markedMapReindexSlice Y.hom n (stableMapObjectProperty Y.hom n) σ hP
    let i₀ := (Over.forget B).op.toPseudofunctor.whiskerLeft (markedCurveStackReindex.{0} n σ)
    let c₀ := (Over.forget B).op.toPseudofunctor.whiskerLeft (curvePseudofunctorReindex.{0} n σ)
    let q₀ := (universalPrestableCurve.{0} n).projectionOver B
    let Rξ := (R.app a).toFunctor.obj ξ
    let c' := (c₀.app a).toFunctor.obj c
    let e0ξ : (p₀.app a).toFunctor.obj Rξ ≅
        (i₀.app a).toFunctor.obj ((p₀.app a).toFunctor.obj ξ) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e0 a)).app ξ
    let d0c : (i₀.app a).toFunctor.obj ((q₀.app a).toFunctor.obj c) ≅
        (q₀.app a).toFunctor.obj c' :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (universalPrestableCurveRelabel_projection_iso.{0} n σ B) a)).symm).app c
    let α' : (p₀.app a).toFunctor.obj Rξ ≅ (q₀.app a).toFunctor.obj c' :=
      e0ξ ≪≫ (i₀.app a).toFunctor.mapIso α ≪≫ d0c
    yoneda.preimage (c'.val.section_.hom ≫ (MarkedCurveSections.familyHom α'.inv).left.hom ≫
        ((mp.hom.as.app a).toNatTrans.app Rξ).hom.iso.hom.1.left.hom) ≫
      Rξ.obj.of.obj.map ≫ pullback.fst Y.hom g =
    yoneda.preimage (c.val.section_.hom ≫ (MarkedCurveSections.familyHom α.inv).left.hom ≫
        ((mp.hom.as.app a).toNatTrans.app ξ).hom.iso.hom.1.left.hom) ≫
      ξ.obj.of.obj.map ≫ pullback.fst Y.hom g := by
  dsimp only
  let P := stableMapObjectProperty Y.hom n
  let a : LocallyDiscrete (Over B)ᵒᵖ := ⟨op (Over.mk g)⟩
  let R := markedMapReindexSlice Y.hom n P σ hP
  let i₀ := (Over.forget B).op.toPseudofunctor.whiskerLeft (markedCurveStackReindex.{0} n σ)
  let c₀ := (Over.forget B).op.toPseudofunctor.whiskerLeft (curvePseudofunctorReindex.{0} n σ)
  let q₀ := (universalPrestableCurve.{0} n).projectionOver B
  let Rξ := (R.app a).toFunctor.obj ξ
  let c' := (c₀.app a).toFunctor.obj c
  let Pξ := (p₀.app a).toFunctor.obj ξ
  let Qc := (q₀.app a).toFunctor.obj c
  let e0ξ : (p₀.app a).toFunctor.obj Rξ ≅
      (i₀.app a).toFunctor.obj Pξ :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e0 a)).app ξ
  let d0c : (i₀.app a).toFunctor.obj Qc ≅ (q₀.app a).toFunctor.obj c' :=
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (universalPrestableCurveRelabel_projection_iso.{0} n σ B) a)).symm).app c
  let α' : (p₀.app a).toFunctor.obj Rξ ≅ (q₀.app a).toFunctor.obj c' :=
    e0ξ ≪≫ (i₀.app a).toFunctor.mapIso α ≪≫ d0c
  have hRξ : Rξ = (markedMapReindexSliceApp Y.hom n P σ hP a).obj ξ :=
    congrArg (fun F => F.obj ξ) (markedMapReindexSlice_app Y.hom n P σ hP a)
  have hRξ_total : Rξ.obj.of.obj.curve.total = ξ.obj.of.obj.curve.total := by
    rw [hRξ]
    rfl
  have hRξ_map : eqToHom hRξ_total ≫ ξ.obj.of.obj.map = Rξ.obj.of.obj.map := by
    have aux :
        ∀ (z : (stableMapSlicePseudofunctor Y.hom n).obj a)
          (hz : z = (markedMapReindexSliceApp Y.hom n P σ hP a).obj ξ),
          eqToHom (by rw [hz]; rfl : z.obj.of.obj.curve.total = ξ.obj.of.obj.curve.total) ≫
            ξ.obj.of.obj.map = z.obj.of.obj.map := by
      rintro _ rfl
      exact Category.id_comp _
    exact aux Rξ hRξ
  have hpre : ∀ {C₁ C₂ Z : Scheme.{0}} (h : C₁ = C₂)
      (m₁ : C₁ ⟶ Z) (m₂ : C₂ ⟶ Z) (_hm : eqToHom h ≫ m₂ = m₁)
      (ψ₁ : yoneda.obj T ⟶ yoneda.obj C₁) (ψ₂ : yoneda.obj T ⟶ yoneda.obj C₂)
      (_hψ : ψ₁ ≫ eqToHom (congrArg yoneda.obj h) = ψ₂),
      yoneda.preimage ψ₁ ≫ m₁ = yoneda.preimage ψ₂ ≫ m₂ := by
    rintro C₁ C₂ Z rfl m₁ m₂ hm ψ₁ ψ₂ hψ
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm hψ
    rw [hm, hψ]
  refine hpre hRξ_total
    (Rξ.obj.of.obj.map ≫ pullback.fst Y.hom g)
    (ξ.obj.of.obj.map ≫ pullback.fst Y.hom g)
    (by rw [← Category.assoc, hRξ_map]) _ _ ?_
  have hc'_eq : c' = (MarkedCurveSections.reindexCurveFunctor σ T).obj c := by
    dsimp only [c', c₀]
    rw [Pseudofunctor.whiskerLeft_app]
    change ((curvePseudofunctorReindex.{0} n σ).app ⟨op T⟩).toFunctor.obj c = _
    rw [curvePseudofunctorReindex_app]
    rfl
  have h_c'_space :
      (MarkedCurveSections.familyOf c'.obj).space.left.obj =
        (MarkedCurveSections.familyOf c.obj).space.left.obj :=
    (congrArg (fun z : MarkedCurveSections.Curve n T =>
        (MarkedCurveSections.familyOf z.obj).space.left.obj) hc'_eq).trans
      ((congrArg (fun Z : MarkedCurveSections.Family n T =>
          (MarkedCurveSections.familyOf Z).space.left.obj)
        (MarkedCurveSections.reindexCurveFunctor_obj_obj σ T c)).trans
        (congrArg (fun S => S.left.obj)
          (MarkedCurveSections.reindexFamilyFunctor_obj_space σ T c.obj)))
  have hc'_sec : c'.val.section_.hom ≫ eqToHom h_c'_space = c.val.section_.hom := by
    have h1 : ∀ {z w : MarkedCurveSections.Curve n T} (h : z = w),
        z.val.section_.hom ≫
          eqToHom (congrArg (fun u : MarkedCurveSections.Curve n T =>
            (MarkedCurveSections.familyOf u.obj).space.left.obj) h) =
        w.val.section_.hom := by
      rintro _ _ rfl
      exact Category.comp_id _
    rw [show eqToHom h_c'_space =
        eqToHom (congrArg (fun u : MarkedCurveSections.Curve n T =>
          (MarkedCurveSections.familyOf u.obj).space.left.obj) hc'_eq) ≫
        eqToHom ((congrArg (fun Z : MarkedCurveSections.Family n T =>
            (MarkedCurveSections.familyOf Z).space.left.obj)
          (MarkedCurveSections.reindexCurveFunctor_obj_obj σ T c)).trans
          (congrArg (fun S => S.left.obj)
            (MarkedCurveSections.reindexFamilyFunctor_obj_space σ T c.obj))) by
      rw [eqToHom_trans]]
    rw [← Category.assoc, h1 hc'_eq]
    exact MarkedCurveSections.reindexCurveFunctor_obj_val_section σ T c
  have hα'_inv :
      (MarkedCurveSections.familyHom α'.inv).left.hom =
        (MarkedCurveSections.familyHom d0c.inv).left.hom ≫
        (MarkedCurveSections.familyHom ((i₀.app a).toFunctor.map α.inv)).left.hom ≫
        (MarkedCurveSections.familyHom e0ξ.inv).left.hom := by
    have hα'_raw : α'.inv = d0c.inv ≫ ((i₀.app a).toFunctor.map α.inv) ≫ e0ξ.inv := by
      dsimp only [α']
      simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
    rw [hα'_raw, familyHom_comp_left_hom_aux, familyHom_comp_left_hom_aux]
  have hd0c_left :=
    universalPrestableCurveRelabel_projection_iso_symm_app_inv_familyHom n σ B T g c
  dsimp only at hd0c_left
  change (MarkedCurveSections.familyHom d0c.inv).left.hom = _ at hd0c_left
  have hi0_α_left :
      (MarkedCurveSections.familyHom ((i₀.app a).toFunctor.map α.inv)).left.hom =
        eqToHom (congrArg (fun S' => S'.left.obj)
          (familyOf_markedCurveStackReindex_space σ Qc)) ≫
          (MarkedCurveSections.familyHom α.inv).left.hom ≫
        eqToHom (congrArg (fun S' => S'.left.obj)
          (familyOf_markedCurveStackReindex_space σ Pξ)).symm :=
    familyHom_markedCurveStackReindex_map n σ T α.inv
  obtain ⟨_, hr⟩ := forgetfulMorphismOn_reindexComponents Y.hom n P σ hP
  obtain ⟨hY, _⟩ := hr a ξ
  have hHEq_left_hom :
      ∀ {X₁ Y₁ X₂ Y₂ : (markedCurveFamilies.{0} n).obj ⟨op T⟩}
        {u : X₁ ⟶ Y₁} {v : X₂ ⟶ Y₂}
        (hX : X₁ = X₂) (hY' : Y₁ = Y₂) (_huv : HEq u v),
        u.hom.iso.hom.1.left.hom ≫
          eqToHom (congrArg (fun Z : (markedCurveFamilies.{0} n).obj ⟨op T⟩ =>
            Z.obj.of.space.left.obj) hY') =
        eqToHom (congrArg (fun Z : (markedCurveFamilies.{0} n).obj ⟨op T⟩ =>
            Z.obj.of.space.left.obj) hX) ≫ v.hom.iso.hom.1.left.hom := by
    rintro X₁ Y₁ X₂ Y₂ u v rfl rfl huv
    cases eq_of_heq huv
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have hhe0_left := hHEq_left_hom rfl hY.symm (he0 a ξ)
  simp only [eqToHom_refl, Category.id_comp] at hhe0_left
  rw [markedCurveFamilies_comp_left_hom] at hhe0_left
  have hL_e0 :
      (((markedCurveStackLiftToFamilies n B).app a).toFunctor.map
          (ULift.up ((e0.hom.as.app a).toNatTrans.app ξ))).hom.iso.hom.1.left.hom =
        (MarkedCurveSections.familyHom e0ξ.hom).left.hom := by
    have he0ξ_hom : ((e0.hom.as.app a).toNatTrans.app ξ) = e0ξ.hom := by
      simp only [e0ξ, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have h := CategoryTheory.Functor.congr_hom (markedCurveStackLiftToFamilies_app_eq n B a)
      (ULift.up e0ξ.hom)
    simp only [Functor.comp_map, ULiftHom.down_map] at h
    rw [eqToHom_proof_irrel _ rfl, eqToHom_refl, Category.id_comp] at h
    rw [eqToHom_proof_irrel _ rfl, eqToHom_refl, Category.comp_id] at h
    rw [he0ξ_hom, familyHom_left_hom_aux]
    exact congrArg (fun f => f.hom.iso.hom.1.left.hom) h
  rw [hL_e0] at hhe0_left
  have ht_mp :
      ((((Over.forget B).op.toPseudofunctor.whiskerLeft
          (markedCurveFamiliesReindex.{0} n σ)).app a).toFunctor.map
            ((mp.hom.as.app a).toNatTrans.app ξ)).hom.iso.hom.1.left.hom =
        eqToHom (markedCurveFamiliesReindex_obj_space_left_obj n σ T _) ≫
          ((mp.hom.as.app a).toNatTrans.app ξ).hom.iso.hom.1.left.hom ≫
        eqToHom (markedCurveFamiliesReindex_obj_space_left_obj n σ T _).symm :=
    markedCurveFamiliesReindex_map_left_hom n σ T ((mp.hom.as.app a).toNatTrans.app ξ)
  rw [ht_mp] at hhe0_left
  have he0_cancel :
      (MarkedCurveSections.familyHom e0ξ.inv).left.hom ≫
        (MarkedCurveSections.familyHom e0ξ.hom).left.hom = 𝟙 _ := by
    rw [← familyHom_comp_left_hom_aux, e0ξ.inv_hom_id, familyHom_id_left_hom_aux]
  have hmp_step :
      (MarkedCurveSections.familyHom e0ξ.inv).left.hom ≫
        ((mp.hom.as.app a).toNatTrans.app Rξ).hom.iso.hom.1.left.hom ≫
        eqToHom (congrArg yoneda.obj hRξ_total) =
      eqToHom (markedCurveFamiliesReindex_obj_space_left_obj n σ T _) ≫
        ((mp.hom.as.app a).toNatTrans.app ξ).hom.iso.hom.1.left.hom := by
    rw [← hhe0_left]
    simp only [← Category.assoc]
    rw [he0_cancel, Category.id_comp]
    simp only [Category.assoc, eqToHom_trans]
    have htail :
        eqToHom (((markedCurveFamiliesReindex_obj_space_left_obj n σ T _).symm.trans
          (congrArg (fun Z : (markedCurveFamilies.{0} n).obj ⟨op T⟩ =>
            Z.obj.of.space.left.obj) hY.symm)).trans
          (congrArg yoneda.obj hRξ_total)) = 𝟙 _ := by
      rw [eqToHom_proof_irrel _ rfl, eqToHom_refl]
    rw [htail]
    erw [Category.comp_id]
  rw [hα'_inv]
  simp only [Category.assoc]
  rw [hmp_step, hd0c_left, hi0_α_left]
  simp only [Category.assoc]
  have hmid :
      eqToHom (congrArg (fun S' => S'.left.obj)
        (familyOf_markedCurveStackReindex_space σ Pξ)).symm ≫
      eqToHom (markedCurveFamiliesReindex_obj_space_left_obj n σ T _) = 𝟙 _ := by
    rw [eqToHom_trans, eqToHom_proof_irrel _ rfl, eqToHom_refl]
  rw [← Category.assoc (eqToHom (congrArg (fun S' => S'.left.obj)
      (familyOf_markedCurveStackReindex_space σ Pξ)).symm),
    hmid, Category.id_comp]
  rw [← Category.assoc (eqToHom _), eqToHom_trans, ← Category.assoc c'.val.section_.hom,
    eqToHom_proof_irrel _ h_c'_space, hc'_sec]

end HodgeAtoms.Stack
