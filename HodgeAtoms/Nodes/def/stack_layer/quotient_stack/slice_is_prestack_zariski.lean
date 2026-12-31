module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_prestack
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

/-- The slice quotient stack `[P/G]` on `Sch/S` is a prestack for the Zariski topology of `Sch/S`:
the Zariski topology is coarser than the fpqc topology, for which `[P/G]` is a prestack. -/
@[blueprint "def.stack_layer.quotient_stack.slice_is_prestack_zariski"]
theorem quotientSlice_isPrestack_zariski (G P : Over S) [GrpObj G] [ModObj G P] :
    (quotientSlice G P).IsPrestack (Scheme.zariskiTopology.over S) where
  isSheaf {T} M N := by
    have hle : (Scheme.zariskiTopology.over S).over T ≤ (Scheme.fpqcTopology.over S).over T := by
      intro X R hR
      rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff] at hR ⊢
      exact Scheme.zariskiTopology_le_fpqcTopology _ hR
    have := quotientSlice_isPrestack G P
    exact Presheaf.IsSheaf.of_le hle (Pseudofunctor.IsPrestack.isSheaf _ M N)

end HodgeAtoms.Stack
