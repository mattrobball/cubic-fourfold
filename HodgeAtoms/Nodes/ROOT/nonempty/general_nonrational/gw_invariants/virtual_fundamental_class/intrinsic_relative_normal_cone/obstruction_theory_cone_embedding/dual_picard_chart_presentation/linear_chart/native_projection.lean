module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map)
namespace HodgeAtoms.Stack

universe v u

/-- Transport the native projection through total stack comparison and
the equivalence from the enlarged site to the chart site. -/
noncomputable def chartNativeProjectionComparison
    {C B D S : Type*} [Category* C] [Category* B] [Category* D] [Category* S]
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
    (e : X.CoGrothendieck ≌ B) (P : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v, u})
    (p : D ⥤ S) (j : S ⥤ B)
    (m : D ⥤ (totalStack (X := X) (e.functor.op.toPseudofunctor.comp P)).CoGrothendieck)
    (α : p ⋙ j ⋙ e.inverse ≅
      m ⋙ map (totalStackProj (X := X) (e.functor.op.toPseudofunctor.comp P))) :
    p ⋙ j ≅ ((m ⋙ totalStackComparison (e.functor.op.toPseudofunctor.comp P)) ⋙
      coGrothendieckPrecomp e.functor P) ⋙ forget P :=
  let L := e.functor.op.toPseudofunctor.comp P
  (Functor.rightUnitor (p ⋙ j)).symm ≪≫
    Functor.isoWhiskerLeft (p ⋙ j) e.counitIso.symm ≪≫
    Functor.isoWhiskerRight α e.functor ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft m
      (eqToIso (totalStackComparison_over L).symm)) e.functor

end HodgeAtoms.Stack
