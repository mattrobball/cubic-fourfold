module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import HodgeAtoms.Nodes.def.stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.indexed_relative_two_fibre_product_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.iterated_product_smooth_projections
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The canonical map to `S` of the finite relative product of copies of a smooth atlas
is representable smooth: it agrees with a projection to a factor followed by the atlas map. -/
@[blueprint "relative_cech_target_data_smooth"]
theorem relativeCechTargetData_smooth
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor) (n : SemiSimplexCategoryᵒᵖ) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (indexedRelativeTwoFibreProductData n.unop.len (Equiv.refl (Fin (n.unop.len + 1)))
        S.toSchPseudofunctor (fun _ => a.U) (fun _ => a.map)).2.1 := by
  have hProj := iteratedProductSmoothProjections n.unop.len
    (Equiv.refl (Fin (n.unop.len + 1))) S hS (fun _ => a.U) (fun _ => a.map)
    (fun _ => a.isSmooth) (0 : Fin (n.unop.len + 1))
  have hComp := compositionRepresentableSmooth
    ((indexedRelativeTwoFibreProductData n.unop.len (Equiv.refl (Fin (n.unop.len + 1)))
      S.toSchPseudofunctor (fun _ => a.U) (fun _ => a.map)).2.2 (0 : Fin (n.unop.len + 1))).1
    a.map hProj a.isSmooth
  exact isRepresentableWith_of_iso
    ((indexedRelativeTwoFibreProductData n.unop.len (Equiv.refl (Fin (n.unop.len + 1)))
      S.toSchPseudofunctor (fun _ => a.U) (fun _ => a.map)).2.2 (0 : Fin (n.unop.len + 1))).2
    hComp

end HodgeAtoms.Stack
