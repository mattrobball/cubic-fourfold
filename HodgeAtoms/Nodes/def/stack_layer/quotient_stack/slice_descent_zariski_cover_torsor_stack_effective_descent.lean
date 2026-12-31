module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.sieve_reduction
public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

@[blueprint "slice_descent_zariski_cover_torsor_stack_effective_descent"]
theorem quotientSlice_terminal_essSurj_zariski (G : Over S) [GrpObj G]
    {Q : Over S} (_hQ : IsTerminal Q) [ModObj G Q]
    {T : Over S} (R : Sieve T)
    (hR : R ∈ Scheme.zariskiTopology.over S T) :
    ((quotientSlice G Q).toDescentData (fun f : R.arrows.category => f.obj.hom)).EssSurj := by
  exact quotientSlice_terminal_essSurj_zariski_of_openCovers G _hQ
    (fun {_T : Over S} {_I : Type (u + 1)} U f hf hcov =>
      quotientSlice_terminal_essSurj_zariski_openCover G _hQ U f hf hcov) R hR

end HodgeAtoms.Stack
