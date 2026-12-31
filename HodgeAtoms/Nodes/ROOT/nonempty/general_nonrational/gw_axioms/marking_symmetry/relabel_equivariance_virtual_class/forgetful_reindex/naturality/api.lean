module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
theorem forgetfulMorphismOn_reindex_naturality
    {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin n))
    (hP : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY n).obj T),
      P.prop T η → P.prop T ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) (X : P.fullsubcategory.obj a) :
    let r := markedMapReindexSlice sY n P σ hP
    let p := (Over.forget S).op.toPseudofunctor
    let t := markedCurveFamiliesReindex.{u} n σ
    let F := forgetfulMorphismOn P
    HEq (((F ≫ p.whiskerLeft t).naturality f).hom.toNatTrans.app X).hom.iso.hom.1.left.hom
      (((liftStrongTrans.{u+1} r ≫ F).naturality f).hom.toNatTrans.app X).hom.iso.hom.1.left.hom := by
  intro r p t F
  have ht (c d : LocallyDiscrete Scheme.{u}ᵒᵖ) (g : c ⟶ d)
      (Z : (markedCurveFamilies.{u} n).obj c) :
      ((t.naturality g).hom.toNatTrans.app Z).hom.iso.hom.1.left.hom = 𝟙 _ := by
    as_aux_lemma =>
      change ((markedCurveFamiliesReindexNatIso n σ g).hom.app Z).hom.iso.hom.1.left.hom = _
      rw [markedCurveFamiliesReindexNatIso_hom_app, eqToIso.hom,
        markedCurveFamilies_eqToHom_left_hom]
      rfl
  have htMap (c d : LocallyDiscrete Scheme.{u}ᵒᵖ) (g : c ⟶ d)
      (Z : (markedCurveFamilies.{u} n).obj c) (W : (markedCurveFamilies.{u} n).obj d)
      (ψ : W ⟶ ((markedCurveFamilies.{u} n).map g).toFunctor.obj Z) :
      HEq (((t.app d).toFunctor.map ψ ≫ (t.naturality g).hom.toNatTrans.app Z).hom.iso.hom.1.left.hom)
        ψ.hom.iso.hom.1.left.hom := by
    as_aux_lemma =>
      apply heq_of_eq
      refine (markedCurveFamilies_comp_left_hom _ _).trans ?_
      erw [ht c d g Z, Category.comp_id]
      rfl
  have hp (Z : P.fullsubcategory.obj a) :
      HEq (((forgetfulMorphismOn P).naturality f).hom.toNatTrans.app Z).hom.iso.hom.1.left.hom
        (Limits.PreservesPullback.iso yoneda Z.obj.of.obj.curve.toBase f.as.unop.left).hom := by
    as_aux_lemma =>
      apply heq_of_eq
      rfl
  have compare {D E : Scheme.{u}} (q : D ⟶ a.as.unop.left) (q' : E ⟶ a.as.unop.left)
      (e : D = E) (h : HEq q q') :
      HEq (Limits.PreservesPullback.iso yoneda q f.as.unop.left).hom
        (Limits.PreservesPullback.iso yoneda q' f.as.unop.left).hom := by
    subst e
    cases h
    exact HEq.rfl
  have hr : (((liftStrongTrans.{u + 1} r).naturality f).hom.toNatTrans.app X).down =
      (r.naturality f).hom.toNatTrans.app X := by
    change (𝟙 _ ≫ (r.naturality f).hom.toNatTrans.app X ≫ 𝟙 _) = _
    rw [Category.id_comp, Category.comp_id]
  have hleft :
      ((F.app b).toFunctor.map
        (((liftStrongTrans.{u + 1} r).naturality f).hom.toNatTrans.app X)).hom.iso.hom.1.left.hom =
      𝟙 _ := by
    as_aux_lemma =>
      change yoneda.map (((liftStrongTrans.{u + 1} r).naturality f).hom.toNatTrans.app X).down.hom.iso.hom.hom.curve.hom = _
      rw [hr]
      exact (congrArg yoneda.map (markedMapReindexSliceNatObj_hom_curve_hom sY n P σ hP f X)).trans
        (yoneda.map_id _)
  have h₁ :
      HEq (((F ≫ p.whiskerLeft t).naturality f).hom.toNatTrans.app X).hom.iso.hom.1.left.hom
        ((F.naturality f).hom.toNatTrans.app X).hom.iso.hom.1.left.hom := by
    as_aux_lemma =>
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      exact htMap _ _ (p.map f) ((F.app a).toFunctor.obj X) _ ((F.naturality f).hom.toNatTrans.app X)
  have h₂ :
      HEq (((liftStrongTrans.{u+1} r ≫ F).naturality f).hom.toNatTrans.app X).hom.iso.hom.1.left.hom
        ((F.naturality f).hom.toNatTrans.app ((r.app a).toFunctor.obj X)).hom.iso.hom.1.left.hom := by
    as_aux_lemma =>
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      apply heq_of_eq
      refine (markedCurveFamilies_comp_left_hom _ _).trans ?_
      erw [hleft, Category.id_comp]
      rfl
  have hc := compare X.obj.of.obj.curve.toBase
    ((r.app a).toFunctor.obj X).obj.of.obj.curve.toBase rfl HEq.rfl
  exact h₁.trans ((hp X).trans (hc.trans ((hp ((r.app a).toFunctor.obj X)).symm.trans h₂.symm)))

end HodgeAtoms.Stack
