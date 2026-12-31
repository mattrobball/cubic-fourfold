module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.forgetful_reindex.naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the target map commutes with permuting the marked points. -/
theorem forgetfulMorphismOn_reindexComponents
    {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin n))
    (hP : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY n).obj T),
      P.prop T η → P.prop T ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩) :
    ∃ e : liftStrongTrans.{u + 1} (markedMapReindexSlice sY n P σ hP) ≫ forgetfulMorphismOn P ≅
      forgetfulMorphismOn P ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft (markedCurveFamiliesReindex.{u} n σ),
      ∀ a (x : P.fullsubcategory.obj a),
        ∃ h : _ = _, (e.hom.as.app a).toNatTrans.app x = eqToHom h := by
  let r := markedMapReindexSlice sY n P σ hP
  let p := (Over.forget S).op.toPseudofunctor
  let t := markedCurveFamiliesReindex.{u} n σ
  let F := forgetfulMorphismOn P
  let L := liftStrongTrans.{u+1} r ≫ F
  let R := F ≫ p.whiskerLeft t
  have obj (T : LocallyDiscrete (Over S)ᵒᵖ) (X : P.fullsubcategory.obj T) :
      (L.app T).toFunctor.obj X = (R.app T).toFunctor.obj X := by rfl
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents (fun X => eqToIso (obj T X)) (by
      intro X Y φ
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      apply markedCurveFamilies_hom_ext
      exact congrArg yoneda.map (markedMapReindexSliceApp_map_curve_hom sY n P σ hP T φ.down)))) ?_, fun a x => ⟨obj a x, rfl⟩⟩
  intro a b f
  apply Cat.Hom₂.ext
  ext X
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
    eqToIso.hom]
  have square {T : Scheme.{u}} {A : Type (u+1)} [Category.{u+1} A]
      (V : A ⥤ (markedCurveFamilies.{u} n).obj ⟨op T⟩)
      {x y : (markedCurveFamilies.{u} n).obj ⟨op T⟩} {z w : A}
      (i : x = y) (j : z = w) (g : y ⟶ V.obj w) (k : x ⟶ V.obj z)
      (e : HEq g.hom.iso.hom.1.left.hom k.hom.iso.hom.1.left.hom) :
      eqToHom i ≫ g = k ≫ V.map (eqToHom j) := by
    subst i j
    rw [eqToHom_refl, eqToHom_refl, V.map_id, Category.id_comp, Category.comp_id]
    exact markedCurveFamilies_hom_ext (eq_of_heq e)
  exact square (T := b.as.unop.left) ((markedCurveFamilies.{u} n).map (p.map f)).toFunctor
    (obj b ((P.fullsubcategory.map f).toFunctor.obj X)) (obj a X)
    ((R.naturality f).hom.toNatTrans.app X) ((L.naturality f).hom.toNatTrans.app X)
    (forgetfulMorphismOn_reindex_naturality sY n P σ hP f X)

end HodgeAtoms.Stack
