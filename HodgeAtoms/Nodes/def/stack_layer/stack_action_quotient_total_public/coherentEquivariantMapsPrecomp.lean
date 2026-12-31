module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))






/-- Pull back equivariant maps and their modifications along an equivariant map of schemes. -/
def coherentEquivariantMapsPrecomp
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {Q R : Mod (Over S) G.X} (a : Q ⟶ R) :
    CoherentEquivariantMaps G A R ⥤ CoherentEquivariantMaps G A Q := by
  let L := schemeActionLabelsMap G a
  let P := Pseudofunctor.Grothendieck.forget A.action
  let pre := (Functor.whiskeringLeft (SchemeActionLabels G Q) (SchemeActionLabels G R)
    A.action.Grothendieck).obj L
  let preBase := (Functor.whiskeringLeft (SchemeActionLabels G Q) (SchemeActionLabels G R)
    (Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))).obj L
  let forgetR := (Functor.whiskeringRight (SchemeActionLabels G R) _ _).obj P
  let forgetQ := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj P
  let incl : CoherentEquivariantMaps G A R ⥤ _ := Functor.Fiber.fiberInclusion
  refine Functor.Fiber.inducedFunctor (F := incl ⋙ pre) ?_
  change (incl ⋙ pre) ⋙ forgetQ = _
  have comm : pre ⋙ forgetQ = forgetR ⋙ preBase := rfl
  refine (Functor.assoc _ _ _).trans ((congrArg (incl ⋙ ·) comm).trans ?_)
  refine (Functor.assoc _ _ _).symm.trans ?_
  have hIncl : incl ⋙ forgetR =
      (Functor.const (CoherentEquivariantMaps G A R)).obj
        (Grothendieck.forget (schemeActionPoints G R.X ⋙ discreteCat.{u, u})) :=
    Functor.Fiber.fiberInclusion_comp_eq_const
  exact congrArg (· ⋙ preBase) hIncl



section Torsors







end Torsors

end HodgeAtoms.Stack
