module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For morphisms `i : Y' ⟶ Y` and `g : Z ⟶ Y` of stacks over a base scheme `B`, the first
projection `Z ×_Y Y' ⟶ Z` of their 2-fibre product is a closed immersion when `i` is a closed
immersion: base change of a closed immersion along `g`. -/
theorem isClosedImmersion_twoFibreProductFst {B : Scheme.{u}}
    {Y' Y Z : StackOver B} (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (hi : IsClosedImmersion i.left) :
    IsClosedImmersion (StackOver.twoFibreProductFst g i).left := by
  have hcart : IsTwoCartesian (StackOver.twoFibreProductFst g i).left
      (StackOver.twoFibreProductSnd g i).left g.left i.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian (Over.Hom.left g) (Over.Hom.left i)
  exact (isClosedImmersion_iff_isRepresentableWith _).2
    (isRepresentableWith_fst_of_isTwoCartesian hcart
      ((isClosedImmersion_iff_isRepresentableWith i.left).1 hi))

end HodgeAtoms.Stack
