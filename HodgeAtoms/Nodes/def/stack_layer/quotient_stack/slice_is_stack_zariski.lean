module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_prestack_zariski
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.AlgebraicGeometry.Sites.BigZariski

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

/-- The slice quotient stack `[P/G]` on `Sch/S` is a stack for the Zariski topology of `Sch/S`:
the fppf stack property of Stacks Lemma 95.15.2 (tag 04UV) restricted to Zariski covers, with
object descent by relative glueing (tag 01LH). See the node for the trivial-group concrete case. -/
@[blueprint "def.stack_layer.quotient_stack.slice_is_stack_zariski"]
theorem quotientSlice_isStack_zariski (G P : Over S) [GrpObj G] [ModObj G P] :
    (quotientSlice G P).IsStack (Scheme.zariskiTopology.over S) := by
  have hJ : Scheme.zariskiTopology.over S =
      (Scheme.zariskiPrecoverage.comap (Over.forget S)).toGrothendieck :=
    over_toGrothendieck_eq_toGrothendieck_comap_forget _ S
  have hpre := quotientSlice_isPrestack_zariski G P
  rw [hJ] at hpre ⊢
  refine Pseudofunctor.IsStack.of_precoverage (fun T R hR => ?_)
  have hgen := Precoverage.generate_mem_toGrothendieck hR
  obtain ⟨I, U, f, rfl⟩ := R.exists_eq_ofArrows
  simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows,
    Scheme.ofArrows_mem_precoverage_iff, Over.forget_map] at hR
  have hff := ((quotientSlice G P).isPrestackFor _ hgen)
  rw [Pseudofunctor.isPrestackFor_ofArrows_iff] at hff
  rw [Pseudofunctor.isStackFor_ofArrows_iff]
  have := hff.some.full
  have := hff.some.faithful
  have := quotientSlice_essSurj_toDescentData_zariskiCover G P U f hR.2 hR.1
  exact { }

end HodgeAtoms.Stack
