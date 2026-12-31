module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.category
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_mod
public import TauCeti.CategoryTheory.EquivalenceRelation

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))









section Torsors


open Pseudofunctor.CoGrothendieck QuotientStack

/-- The pullback projection from a restricted torsor is equivariant. -/
theorem torsorPullbackFst_isModHom {U V : Over S}
    (r : QuotientStackObj G.X (Over.mk (𝟙 S)) U) (f : V ⟶ U) :
    letI : ModObj G.X (pullback r.π f) :=
      pullbackModObj r.π f r.isTorsor.actOver
    letI := r.act
    IsModHom G.X (pullback.fst r.π f) := by
  let : ModObj G.X (pullback r.π f) := pullbackModObj r.π f r.isTorsor.actOver
  let := r.act
  refine { smul_hom := ?_ }
  change pullbackSMul r.π f r.isTorsor.actOver ≫ pullback.fst r.π f =
    (G.X ◁ pullback.fst r.π f) ≫ γ[G.X, r.E]
  exact pullback.lift_fst _ _ _




end Torsors

end HodgeAtoms.Stack
