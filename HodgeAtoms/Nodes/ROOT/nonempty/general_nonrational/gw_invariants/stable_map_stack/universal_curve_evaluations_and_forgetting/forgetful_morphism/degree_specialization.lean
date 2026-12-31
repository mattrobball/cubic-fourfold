module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack





set_option backward.isDefEq.respectTransparency false in
/-- For pullback-closed properties `P ≤ Q` at a fibre `T`, the component functor of the forgetful
morphism on `P` is the full inclusion into `Q` followed by the component functor on `Q`. -/
theorem degreeForgetfulMorphism_app {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}
    (P Q : (markedMapSlicePseudofunctor sY n).ObjectProperty)
    [P.IsClosedUnderMapObj] [Q.IsClosedUnderMapObj]
    (T : LocallyDiscrete (Over S)ᵒᵖ) (hPQ : P.prop T ≤ Q.prop T) :
    ((forgetfulMorphismOn P).app T).toFunctor =
      (ULiftHom.down ⋙ (P.prop T).ιOfLE hPQ ⋙ ULiftHom.up) ⋙
        ((forgetfulMorphismOn Q).app T).toFunctor := rfl

set_option backward.isDefEq.respectTransparency false in
/-- For pullback-closed properties `P ≤ Q` at a fibre `T`, the forward naturality comparison of the
forgetful morphism on `P` at `F` is that of the forgetful morphism on `Q` at the same marked map. -/
theorem degreeForgetfulMorphism_naturality_app {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}
    (P Q : (markedMapSlicePseudofunctor sY n).ObjectProperty)
    [P.IsClosedUnderMapObj] [Q.IsClosedUnderMapObj]
    {T T' : LocallyDiscrete (Over S)ᵒᵖ} (f : T ⟶ T') (hPQ : P.prop T ≤ Q.prop T)
    (F : ULiftHom.{u + 1} (P.prop T).FullSubcategory) :
    ((forgetfulMorphismOn P).naturality f).hom.toNatTrans.app F =
      ((forgetfulMorphismOn Q).naturality f).hom.toNatTrans.app
        ⟨F.obj, hPQ _ F.property⟩ := rfl

end HodgeAtoms.Stack
