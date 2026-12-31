module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_projection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_projection

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map)

namespace HodgeAtoms.Stack

universe v u

set_option backward.isDefEq.respectTransparency false in
/-- The component of the inverse of `chartNativeProjectionComparison` at an object is the
image under `e.functor` of the inverse projection component followed by the counit. -/
theorem chartNativeProjectionComparison_inv_app
    {C B D S : Type*} [Category* C] [Category* B] [Category* D] [Category* S]
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
    (e : X.CoGrothendieck ≌ B) (P : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v, u})
    (p : D ⥤ S) (j : S ⥤ B)
    (m : D ⥤ (totalStack (X := X) (e.functor.op.toPseudofunctor.comp P)).CoGrothendieck)
    (α : p ⋙ j ⋙ e.inverse ≅
      m ⋙ map (totalStackProj (X := X) (e.functor.op.toPseudofunctor.comp P)))
    (x : D) :
    (chartNativeProjectionComparison e P p j m α).inv.app x =
      e.functor.map (α.inv.app x) ≫ e.counitIso.hom.app ((p ⋙ j).obj x) := by
  simp [chartNativeProjectionComparison]
  exact Category.id_comp _

end HodgeAtoms.Stack
