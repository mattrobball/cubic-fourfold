module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.scalarOne_fiber_naturality
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The inverse unit scalar comparison at the target of an arrow of a total Picard stack
equals the inverse unit scalar comparison at its source composed with the scaled arrow
at `(1, 1)`. -/
theorem normalPicardScaledArrowFrom_one
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P) {x y : P.CoGrothendieck} (f : x ⟶ y) :
    f ≫ (CategoryTheory.Pseudofunctor.CoGrothendieck.ι P y.base).map
        ((L.scalarOne y.base).inv.app y.fiber) =
      (CategoryTheory.Pseudofunctor.CoGrothendieck.ι P x.base).map
          ((L.scalarOne x.base).inv.app x.fiber) ≫
        normalPicardScaledArrowFrom L f 1 1
          (map_one (O.obj.map f.base.op).hom).symm := by
  let v_y := (L.scalarOne y.base).inv.app y.fiber
  let v_x := (L.scalarOne x.base).inv.app x.fiber
  let hOne : (1 : O.obj.obj (op x.base)) = O.obj.map f.base.op 1 :=
    (map_one (O.obj.map f.base.op).hom).symm
  let A := normalPicardScaledArrowFrom L f 1 1 hOne
  let A' : (⟨x.base, (L.scalar x.base 1).obj x.fiber⟩ : P.CoGrothendieck) ⟶
      ⟨y.base, (L.scalar y.base 1).obj y.fiber⟩ :=
    ⟨f.base,
      (L.scalar x.base 1).map f.fiber ≫
        eqToHom (congrArg
          (fun a => (L.scalar x.base a).obj
            ((P.map f.base.op.toLoc).toFunctor.obj y.fiber)) hOne) ≫
        (L.scalarRestriction f.base 1).inv.app y.fiber⟩
  have hA : A = A' := normalPicardScaledArrowFrom_eq (L := L) f 1 1 hOne
  let Lmid : x ⟶ (⟨y.base, (L.scalar y.base 1).obj y.fiber⟩ : P.CoGrothendieck) :=
    ⟨f.base, f.fiber ≫ (P.map f.base.op.toLoc).toFunctor.map v_y⟩
  let Rmid : x ⟶ (⟨y.base, (L.scalar y.base 1).obj y.fiber⟩ : P.CoGrothendieck) :=
    ⟨f.base,
      v_x ≫ (L.scalar x.base 1).map f.fiber ≫
        eqToHom (congrArg
          (fun a => (L.scalar x.base a).obj
            ((P.map f.base.op.toLoc).toFunctor.obj y.fiber)) hOne) ≫
        (L.scalarRestriction f.base 1).inv.app y.fiber⟩
  have hL : f ≫ (CategoryTheory.Pseudofunctor.CoGrothendieck.ι P y.base).map v_y = Lmid :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq
      (F := P) (b := y.base) (M := y.fiber)
      (M' := (L.scalar y.base 1).obj y.fiber)
      (x := v_y) (V := x) (m := f)
  have hR1 : (CategoryTheory.Pseudofunctor.CoGrothendieck.ι P x.base).map v_x ≫ A =
      (CategoryTheory.Pseudofunctor.CoGrothendieck.ι P x.base).map v_x ≫ A' :=
    congrArg (fun m => (CategoryTheory.Pseudofunctor.CoGrothendieck.ι P x.base).map v_x ≫ m) hA
  have hR2 : (CategoryTheory.Pseudofunctor.CoGrothendieck.ι P x.base).map v_x ≫ A' = Rmid :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq
      (F := P) (a := x.base) (M := x.fiber)
      (M' := (L.scalar x.base 1).obj x.fiber)
      (x := v_x) (W := (⟨y.base, (L.scalar y.base 1).obj y.fiber⟩ : P.CoGrothendieck))
      (m := A')
  have hfib : Lmid = Rmid := by
    refine (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.ext_iff Lmid Rmid).mpr ⟨rfl, ?_⟩
    dsimp only [Lmid, Rmid, v_y, v_x, hOne]
    rw [eqToHom_refl, Category.comp_id]
    simpa only [Category.assoc] using L.scalarOne_fiber_naturality f.base f.fiber
  exact hL.trans (hfib.trans (hR1.trans hR2).symm)

end HodgeAtoms.Stack
