module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The two base projections of the nested pullback maps in
`marked_map_pullback_iso_eq` agree. -/
@[blueprint "marked_map_pullback_curve_base_eq"]
theorem marked_map_pullback_curve_base_eq {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    {U B T₀ T₁ : Over S} (v : U ⟶ B) (a₀ : B ⟶ T₀) (a₁ : B ⟶ T₁)
    (φ₀ : U ⟶ T₀) (φ₁ : U ⟶ T₁) (p₀ : v ≫ a₀ = φ₀) (p₁ : v ≫ a₁ = φ₁)
    (η₀ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T₀)))
    (η₁ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T₁)))
    (ε : ((markedMapSlicePseudofunctor sY n).map a₀.op.toLoc).toFunctor.obj η₀ ≅
      ((markedMapSlicePseudofunctor sY n).map a₁.op.toLoc).toFunctor.obj η₁)
    (θ : ((markedMapSlicePseudofunctor sY n).map φ₀.op.toLoc).toFunctor.obj η₀ ≅
      ((markedMapSlicePseudofunctor sY n).map φ₁.op.toLoc).toFunctor.obj η₁) :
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
    (lhs ≫ pullback.fst (pullback.snd P₁ a₁.left) v.left ≫ pullback.snd P₁ a₁.left =
      rhs ≫ pullback.fst (pullback.snd P₁ a₁.left) v.left ≫ pullback.snd P₁ a₁.left) ∧
    (lhs ≫ pullback.snd (pullback.snd P₁ a₁.left) v.left =
      rhs ≫ pullback.snd (pullback.snd P₁ a₁.left) v.left) := by
  intro c₀ c₁ P₀ P₁ lhs rhs
  have h : lhs ≫ pullback.snd (pullback.snd P₁ a₁.left) v.left =
      rhs ≫ pullback.snd (pullback.snd P₁ a₁.left) v.left := by
    unfold lhs rhs
    erw [PointedPrestableFamily.Hom.hom_comp_toBase,
      PointedPrestableFamily.Hom.hom_comp_toBase]
    rfl
  refine ⟨?_, h⟩
  erw [pullback.condition (f := pullback.snd P₁ a₁.left) (g := v.left)]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ v.left) h).trans (Category.assoc _ _ _))

end HodgeAtoms.Stack
