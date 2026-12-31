module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_from_torsor_stack

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

/-- Effective descent of objects of the slice quotient stack `[P/G]` along a Zariski open cover
in `Sch/S`: for a family `f i : U i ⟶ T` in `Over S` whose underlying scheme maps are open
immersions jointly covering `T`, every descent datum of `[P/G]` along `f` is isomorphic to the
descent datum of an object of `[P/G]` over `T` (relative glueing, Stacks tag 01LH). -/
@[blueprint "def.stack_layer.quotient_stack.slice_descent_zariski_cover"]
theorem quotientSlice_essSurj_toDescentData_zariskiCover (G P : Over S) [GrpObj G] [ModObj G P]
    {T : Over S} {I : Type*} (U : I → Over S) (f : ∀ i, U i ⟶ T)
    (hf : ∀ i, IsOpenImmersion (f i).left) (hcov : ∀ x : T.left, ∃ i, x ∈ Set.range (f i).left) :
    ((quotientSlice G P).toDescentData f).EssSurj := by
  let Q : Over S := Over.mk (𝟙 S)
  have hQ : IsTerminal Q := Over.mkIdTerminal
  letI : ModObj G Q := {
    smul := hQ.from _
    one_smul := hQ.hom_ext _ _
    mul_smul := hQ.hom_ext _ _ }
  have hTors : (quotientSlice G Q).IsStack (Scheme.zariskiTopology.over S) :=
    quotientSlice_terminal_isStack_zariski (G := G) hQ
  exact quotientSlice_essSurj_zariski_of_torsorStack
    G P Q hQ hTors U f hf hcov

end HodgeAtoms.Stack
