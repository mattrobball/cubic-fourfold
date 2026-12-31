module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereSimplicialHomology
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.SetTheory.Cardinal.Free
public import TauCeti.CategoryTheory.Discrete.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The open subscheme of the affine plane over `ℂ` where some coordinate is invertible. -/
def puncturedPlaneOpen : (𝔸(ULift.{0} (Fin 2); S)).Opens :=
  ⨆ i : ULift.{0} (Fin 2), (𝔸(ULift.{0} (Fin 2); S)).basicOpen (AffineSpace.coord S i)





section









end

end HodgeAtoms
