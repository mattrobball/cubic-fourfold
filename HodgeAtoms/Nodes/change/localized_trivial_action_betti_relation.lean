module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_setup
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.betti_map
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.finsupp
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.clear
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.cap
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.polynomial
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable {A : Type} [CommRing A] [Algebra ℚ A]

variable (r : ℕ) (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
variable (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
variable {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
variable (hcoarse : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
variable (coefficients : Localization (equivariantChowDenominators.{0} r) →+* A)

local notation "Lloc" => Localization (equivariantChowDenominators.{0} r)

local notation "Xtriv" => trivialEquivariantDMStack G hG r
local notation "Rpol" => EquivariantChowCoefficients.{0} r
local notation "inclLift" => (fun p : LocalizedTrivialActionBettiIndex r G =>
  DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup Xtriv i) (p.2.1 : ℤ)
    (trivialEquivariantChowLift r G hG p.1.2 p.2.1 p.2.2))

local notation "genFun" => (fun p : LocalizedTrivialActionBettiIndex r G =>
  localizedHomogeneousChowClass (trivialEquivariantDMStack G hG r) (p.2.1 : ℤ)
    (trivialEquivariantChowLift r G hG p.1.2 p.2.1 p.2.2))

local notation "Psi" "(" l ")" =>
  Finsupp.sum l (fun i s => coefficients s •
    localizedTrivialActionBettiValue (A := A) r G hG hproper π hcoarse i)

/-- Equal linear combinations of normalized lifts have equal Betti values. -/
@[blueprint "localized_trivial_action_betti_relation"]
theorem localizedTrivialActionBettiRelation (l l' : LocalizedTrivialActionBettiIndex r G →₀ Lloc)
    (hl : Finsupp.linearCombination Lloc genFun l = Finsupp.linearCombination Lloc genFun l') :
    Psi(l) = Psi(l') := by
  let y := localizedTrivialActionBettiValue (A := A) r G hG hproper π hcoarse
  have eqGen : genFun = fun i => LocalizedEquivariantChow.tmul Xtriv 1 (inclLift i) := by
    funext i
    exact localizedHomogeneousChowClass_eq Xtriv _ _
  rw [eqGen] at hl
  refine localizedLinearCombination_eq_of_sum coefficients _ y ?_ l l' hl
  apply localizedLinearCombination_zero_of_integral (equivariantChowDenominators.{0} r)
  refine localizedEquivariantChow_relation_of_cap Xtriv coefficients inclLift y ?_
  intro s c h
  obtain ⟨f, hf⟩ := trivialActionBettiValue_linearMap r G hG hproper π hcoarse coefficients
  have ht := congrArg f (trivialActionChow_polynomial_relation r G hG hproper s c h)
  rw [map_sum, map_zero] at ht
  refine Eq.trans (Finset.sum_congr rfl ?_) ht
  intro i _
  exact (hf i (c i)).symm

end HodgeAtoms.Stack
