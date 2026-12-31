module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.master_blowup_curves
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]


variable {X I}
  (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)


/-- The action of `ℂˣ` on the complex points of the master blowup `W`, induced by the
lifted action `g.action` of a degeneration geometry `g` whose scaling model is
`(T, projectiveLineChartAction)`. By `g.scaling_standard` this model is the standard
scaling action on `P¹`, under which `a · [x : y] = [x : a y]`; by
`g.blowdown_equivariant`, `g.action` lifts the product action on `X × P¹` that is
trivial on `X` and scaling on `P¹`. The element `λ ∈ ℂˣ` acts through the `ℂ`-point of
`T` given by the inverse of `ClosedPointAction.pointsEquiv`.

Transparent alias of `HodgeAtoms.EquivariantLoop.masterTorusAction`, type-ascribed to the
complex points of `(masterEquivariantTarget X I).over`. -/
abbrev masterTargetMulAction : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
  HodgeAtoms.EquivariantLoop.masterTorusAction X I g



end HodgeAtoms
