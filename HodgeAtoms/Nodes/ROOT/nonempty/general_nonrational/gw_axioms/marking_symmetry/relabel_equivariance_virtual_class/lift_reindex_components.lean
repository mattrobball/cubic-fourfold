module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from the lifted marked-curve stack to families commutes with relabelling. -/
theorem markedCurveStackLiftToFamilies_reindexComponents (n : ℕ) (S : Scheme.{0})
    (σ : Equiv.Perm (Fin n)) :
    ∃ e : liftStrongTrans.{1}
        (UniversalPrestableCurve.restrictMorphism S (markedCurveStackReindex.{0} n σ)) ≫
        markedCurveStackLiftToFamilies n S ≅
      markedCurveStackLiftToFamilies n S ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft (markedCurveFamiliesReindex.{0} n σ),
      ∀ a (x : ((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).obj a),
        (e.inv.as.app a).toNatTrans.app x = 𝟙 _ := by
  let p := (Over.forget S).op.toPseudofunctor
  let F := markedCurveFamilies.{0} n
  let t := markedCurveFamiliesReindex.{0} n σ
  let r := UniversalPrestableCurve.restrictMorphism S (markedCurveStackReindex.{0} n σ)
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y φ
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      let D := ShrinkHoms.inverse.{0} (F.obj (p.obj T))
      change D.map (((markedCurveStackReindex n σ).app (p.obj T)).toFunctor.map φ.down) =
        (t.app (p.obj T)).toFunctor.map (D.map φ.down)
      have h := markedCurveStackReindex_app_map n σ (p.obj T) (x := X) (y := Y) φ.down
      exact (congrArg D.map h).trans
        (shrinkHoms_inverse_map_functor_map ((t.app (p.obj T)).toFunctor.map (D.map φ.down)))))) ?_, fun _ _ => rfl⟩
  intro a b f
  apply Cat.Hom₂.ext
  ext X
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app, Iso.refl_hom]
  let D := ShrinkHoms.inverse.{0} (F.obj (p.obj b))
  let u := (t.app (p.obj b)).toFunctor
  let v := (F.map (p.map f)).toFunctor
  let x := v.obj X
  let y := (t.app (p.obj a)).toFunctor.obj X
  have h := (liftStrongTrans_naturality_hom_down r f X).trans
    (markedCurveStackReindex_naturality_hom_app n σ (p.map f) X)
  have hD : D.map (((liftStrongTrans.{1} r).naturality f).hom.toNatTrans.app X).down =
      (t.naturality (p.map f)).hom.toNatTrans.app X :=
    (congrArg D.map h).trans
      (shrinkHoms_inverse_map_functor_map ((t.naturality (p.map f)).hom.toNatTrans.app X))
  have unitLaw {A B : Type 1} [Category.{1} A] [Category.{1} B]
      (U : B ⥤ B) (V : A ⥤ B) (x : B) (y : A) (m : U.obj x ⟶ V.obj y) :
      𝟙 (U.obj x) ≫ U.map (𝟙 x) ≫ m = (m ≫ 𝟙 (V.obj y)) ≫ V.map (𝟙 y) := by
    rw [U.map_id, V.map_id, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
  exact (unitLaw u v x y ((t.naturality (p.map f)).hom.toNatTrans.app X)).trans
    (congrArg (fun m : u.obj x ⟶ v.obj y => (m ≫ 𝟙 (v.obj y)) ≫ v.map (𝟙 y)) hD.symm)

end HodgeAtoms.Stack
