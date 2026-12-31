module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarMulIsoApp.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe vc uc w
set_option backward.isDefEq.respectTransparency false in
/-- After flattening the native multiplication cell is the multiplication constraint in the Picard fibre. -/
theorem normalNativeMulMap {C : Type uc} [Category.{vc} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (inner : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck)
    (r : R.obj (op inner.base)) (n : ScalarMultiplicationAt L inner r) :
    let x := (ι X inner.base).obj inner.fiber.snd.base
    HEq ((totalStackComparison P).map n.cell)
      ((ι P x).map ((L.scalarMul x r inner.fiber.fst.1.as).hom.app inner.fiber.snd.fiber)) := by
  intro x
  obtain ⟨p, q, hp, hq, _, _, c, hc⟩ := n
  subst p q
  have h := eq_of_heq hc
  subst c
  dsimp only
  rw [nativeScalarMulIsoApp_hom, totalStackComparison_ι]
  exact heq_of_eq (coGrothendieckPrecomp_ι (ι X inner.base) P inner.fiber.snd.base
    ((L.scalarMul x r inner.fiber.fst.1.as).hom.app inner.fiber.snd.fiber))

end HodgeAtoms.Stack
