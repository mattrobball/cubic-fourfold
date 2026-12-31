module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object
public import Mathlib.AlgebraicGeometry.AffineSpace

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "V" n => Over.mk ((AffineSpace (ULift (Fin n)) S) ↘ S)

/-- A good pair for an affine group scheme over a field, with a scheme quotient and
a specified lower bound on the codimension of the complement. -/
@[blueprint "edidin_graham_good_pair"]
structure EdidinGrahamGoodPair (G : Over S) [GrpObj G] (codim : ℕ) where
  dimension : ℕ
  action : ModObj (M := G) (V dimension)
  linear : EdidinGrahamLinearAction S G dimension action
  quotient : Over S
  separated : IsSeparated quotient.hom
  finiteType : LocallyOfFiniteType quotient.hom
  quasiCompact : QuasiCompact quotient.hom
  openTorsor : @QuotientStackObj S G (V dimension) quotient _ action
  isOpen : IsOpenImmersion openTorsor.eps.left
  codimension : topologicalKrullDim
      ((Set.range openTorsor.eps.left)ᶜ : Set (AffineSpace (ULift.{u} (Fin dimension)) S)) +
      (codim : WithBot ℕ∞) ≤ (dimension : WithBot ℕ∞)

end HodgeAtoms.Stack
