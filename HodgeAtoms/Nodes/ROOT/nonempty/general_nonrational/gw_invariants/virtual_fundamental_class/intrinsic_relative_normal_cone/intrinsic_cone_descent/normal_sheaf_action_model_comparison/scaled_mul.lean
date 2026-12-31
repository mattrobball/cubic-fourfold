module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.scalarMul_fiber_naturality
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

theorem normalPicardScaledArrowFrom_mul {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P) {x y : P.CoGrothendieck} (f : x ⟶ y)
    (s t : O.obj.obj (op y.base)) (s' t' : O.obj.obj (op x.base))
    (hs : s' = O.obj.map f.base.op s) (ht : t' = O.obj.map f.base.op t) :
    let k := normalPicardScaledArrowFrom L f t t' ht
    ∃ (hm : s' * t' = O.obj.map f.base.op (s * t))
      (hr : s' = O.obj.map k.base.op s),
      normalPicardScaledArrowFrom L f (s * t) (s' * t') hm ≫
          (Pseudofunctor.CoGrothendieck.ι P y.base).map
            ((L.scalarMul y.base s t).hom.app y.fiber) =
        (Pseudofunctor.CoGrothendieck.ι P x.base).map
            ((L.scalarMul x.base s' t').hom.app x.fiber) ≫
          normalPicardScaledArrowFrom L k s s' hr := by
  subst s'
  subst t'
  dsimp only
  repeat rw [normalPicardScaledArrowFrom_eq]
  let hm : O.obj.map f.base.op s * O.obj.map f.base.op t =
      O.obj.map f.base.op (s * t) :=
    (map_mul (O.obj.map f.base.op).hom s t).symm
  refine ⟨hm, ?_, ?_⟩
  · rfl
  · have hL := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq
        (F := P) (b := y.base)
        (x := (L.scalarMul y.base s t).hom.app y.fiber)
        (m := normalPicardScaledArrowFrom L f (s * t)
          (O.obj.map f.base.op s * O.obj.map f.base.op t) hm)
    have hR := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq
        (F := P) (a := x.base)
        (x := (L.scalarMul x.base (O.obj.map f.base.op s)
          (O.obj.map f.base.op t)).hom.app x.fiber)
        (m := normalPicardScaledArrowFrom L
          (⟨f.base, (L.scalar x.base (O.obj.map f.base.op t)).map f.fiber ≫
            eqToHom (congrArg (fun a => (L.scalar x.base a).obj
              ((P.map f.base.op.toLoc).toFunctor.obj y.fiber)) rfl) ≫
            (L.scalarRestriction f.base t).inv.app y.fiber⟩ :
            (⟨x.base, (L.scalar x.base (O.obj.map f.base.op t)).obj x.fiber⟩ :
              P.CoGrothendieck) ⟶
              ⟨y.base, (L.scalar y.base t).obj y.fiber⟩)
          s (O.obj.map f.base.op s) rfl)
    refine Eq.trans hL ?_
    refine Eq.trans ?_ hR.symm
    repeat rw [normalPicardScaledArrowFrom_eq]
    dsimp only
    congr 1
    dsimp only
    repeat rw [← Category.assoc]
    have hnat := L.scalarMul_fiber_naturality (c := y.base) (d := x.base)
      (p := x.fiber) (q := y.fiber) (s := s) (t := t)
      (s' := O.obj.map f.base.op s) (t' := O.obj.map f.base.op t)
      f.base f.fiber rfl rfl
    dsimp only at hnat
    exact hnat

end HodgeAtoms.Stack
