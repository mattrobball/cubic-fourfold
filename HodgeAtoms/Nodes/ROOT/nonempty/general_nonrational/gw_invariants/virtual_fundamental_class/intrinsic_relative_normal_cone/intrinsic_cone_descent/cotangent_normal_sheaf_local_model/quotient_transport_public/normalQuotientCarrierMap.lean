module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.CategoryTheory.EquivalenceRelation

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u

/-- For an arrow in the Grothendieck total category of the slice quotient
pseudofunctor, the induced map of torsor schemes is the equivariant map to the
restricted target torsor followed by the pullback projection to the target torsor. -/
abbrev normalQuotientCarrierMap {U : Scheme.{schemeLevel}} {A C : Over U} [GrpObj A] [ModObj A C]
    {x y : (quotientSlice A C).CoGrothendieck} (f : x ⟶ y) : x.fiber.E ⟶ y.fiber.E :=
  f.fiber.u ≫ pullback.fst y.fiber.π f.base






universe v












end HodgeAtoms.Stack

