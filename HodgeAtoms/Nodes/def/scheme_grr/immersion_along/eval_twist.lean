module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.variable_twist
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.polynomial_congr
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- On a cycle killed by the first Chern class of a line bundle, tensoring a vector bundle with that line bundle preserves every rational Chern polynomial cap. -/
theorem chernEvalTwistCap (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (G F L : T.Modules) {r : ℕ}
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} G r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} G]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} F]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible T.sheaf.obj T.ringCatSheaf.property L]
    (e : F ≅ ((Stacks.SheafOfModules.Tensor.sheafTensor T.sheaf).obj G).obj L)
    (P : MvPolynomial (Fin r) ℚ) (m : ℕ) (d : ℤ) (a : ℚ) (β : chowGroup C sT d)
    (h : ∀ (b : ℤ) (hb : d = b + 1), (invCap C sT L).capOnChow C sT b
      (chowGroupCast C sT hb β) = 0) :
    totalCap C sT m (chernEval C sT F P)
      (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) d (a ⊗ₜ β)) =
    totalCap C sT m (chernEval C sT G P)
      (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) d (a ⊗ₜ β)) := by
  have hc := chernPolynomialCapCongr C sT F G r d β (chernVariableTwistCap C sT G F L e d β h)
  rw [chernEval_eq, chernEval_eq, totalCap_eq, totalCap_eq, map_sum, map_sum, map_sum, map_sum,
    LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn := hc (MvPolynomial.monomial n 1) m
  rw [MvPolynomial.rename_monomial, TotalChowClass.capFamily_apply, TotalChowClass.capFamily_apply] at hn
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap]
  rw [rationalChowCap_of_tmul, rationalChowCap_of_tmul]
  exact congrArg (fun z => DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j)
    (d - m) ((P.coeff n * a) ⊗ₜ[ℤ] z)) hn

end HodgeAtoms.SchemeGRR
