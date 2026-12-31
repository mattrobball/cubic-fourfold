module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import StacksFrontier.AlgebraicGeometry.Descent.Scheme.OpenSubDatum

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The curve-to-target projection of the two nested pullback maps agrees under the
projected-curve hypothesis used in `marked_map_pullback_iso_eq`. -/
@[blueprint "marked_map_pullback_curve_fst_eq"]
theorem marked_map_pullback_curve_fst_eq {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    {U B T₀ T₁ : Over S} (v : U ⟶ B) (a₀ : B ⟶ T₀) (a₁ : B ⟶ T₁)
    (φ₀ : U ⟶ T₀) (φ₁ : U ⟶ T₁) (p₀ : v ≫ a₀ = φ₀) (p₁ : v ≫ a₁ = φ₁)
    (η₀ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T₀)))
    (η₁ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T₁)))
    (ε : ((markedMapSlicePseudofunctor sY n).map a₀.op.toLoc).toFunctor.obj η₀ ≅
      ((markedMapSlicePseudofunctor sY n).map a₁.op.toLoc).toFunctor.obj η₁)
    (θ : ((markedMapSlicePseudofunctor sY n).map φ₀.op.toLoc).toFunctor.obj η₀ ≅
      ((markedMapSlicePseudofunctor sY n).map φ₁.op.toLoc).toFunctor.obj η₁) :
    let P₀ := η₀.of.obj.curve.toBase
    let P₁ := η₁.of.obj.curve.toBase
    let q₀ := pullback.map P₀ φ₀.left P₀ a₀.left (𝟙 _) v.left (𝟙 _)
      (by simp) (by
        rw [Category.comp_id]
        exact (congrArg (fun q : U ⟶ T₀ => q.left) p₀).symm)
    q₀ ≫ ε.hom.iso.hom.hom.curve.hom ≫ pullback.fst P₁ a₁.left =
        θ.hom.iso.hom.hom.curve.hom ≫ pullback.fst P₁ φ₁.left →
    let c₀ : a₀.op.toLoc ≫ v.op.toLoc = (v ≫ a₀).op.toLoc := rfl
    let c₁ : a₁.op.toLoc ≫ v.op.toLoc = (v ≫ a₁).op.toLoc := rfl
    let P₀ := η₀.of.obj.curve.toBase
    let P₁ := η₁.of.obj.curve.toBase
    let lhs :=
      (((markedMapSlicePseudofunctor sY n).map v.op.toLoc).toFunctor.mapIso ε).hom.iso.hom.hom.curve.hom
    let rhs :=
      (asIso (((markedMapSlicePseudofunctor sY n).mapComp a₀.op.toLoc v.op.toLoc).symm.hom.toNatTrans.app η₀) ≪≫
        eqToIso (congrArg (fun q => ((markedMapSlicePseudofunctor sY n).map q).toFunctor.obj η₀) c₀) ≪≫
        eqToIso (congrArg (fun q : U ⟶ T₀ =>
          ((markedMapSlicePseudofunctor sY n).map q.op.toLoc).toFunctor.obj η₀) p₀) ≪≫
        θ ≪≫
        eqToIso (congrArg (fun q : U ⟶ T₁ =>
          ((markedMapSlicePseudofunctor sY n).map q.op.toLoc).toFunctor.obj η₁) p₁).symm ≪≫
        eqToIso (congrArg (fun q => ((markedMapSlicePseudofunctor sY n).map q).toFunctor.obj η₁) c₁.symm) ≪≫
        asIso (((markedMapSlicePseudofunctor sY n).mapComp a₁.op.toLoc v.op.toLoc).hom.toNatTrans.app η₁)).hom.iso.hom.hom.curve.hom
    lhs ≫ pullback.fst (pullback.snd P₁ a₁.left) v.left ≫ pullback.fst P₁ a₁.left =
      rhs ≫ pullback.fst (pullback.snd P₁ a₁.left) v.left ≫ pullback.fst P₁ a₁.left := by
  subst φ₀ φ₁
  intro P₀ P₁ q₀ h c₀ c₁ P₀' P₁' lhs rhs
  have hq : (pullbackLeftPullbackSndIso P₀ a₀.left v.left).hom ≫ q₀ =
      pullback.fst (pullback.snd P₀ a₀.left) v.left :=
    Stacks.AlgebraicGeometry.pullbackLeftPullbackSndIso_hom_comp_pullbackMap v.left a₀.left P₀
      (by simp) (by simp)
  dsimp only [lhs, rhs]
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp]
  change ((markedMapPull sY n v).map ε.hom).iso.hom.hom.curve.hom ≫
      pullback.fst (pullback.snd P₁ a₁.left) v.left ≫ pullback.fst P₁ a₁.left =
    ((markedMapPullComp sY n a₀ v).inv.app η₀ ≫ θ.hom ≫
      (markedMapPullComp sY n a₁ v).hom.app η₁).iso.hom.hom.curve.hom ≫
      pullback.fst (pullback.snd P₁ a₁.left) v.left ≫ pullback.fst P₁ a₁.left
  erw [MarkedMapPrestack.crv_comp, MarkedMapPrestack.crv_comp
      (sY := sY) (n := n) (A := U) θ.hom ((markedMapPullComp sY n a₁ v).hom.app η₁),
    MarkedMapPrestack.pullComp_inv_curve (sY := sY) (n := n) a₀ v η₀,
    MarkedMapPrestack.pullComp_hom_curve (sY := sY) (n := n) a₁ v η₁,
    MarkedMapPrestack.pull_map_curve (sY := sY) (n := n) v ε.hom]
  erw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, Category.assoc,
    pullbackLeftPullbackSndIso_inv_fst, ← h, reassoc_of% hq]
  rfl

end HodgeAtoms.Stack
