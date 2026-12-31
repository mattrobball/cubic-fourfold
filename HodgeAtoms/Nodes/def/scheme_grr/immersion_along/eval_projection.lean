module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import HodgeAtoms.Nodes.«def».scheme_grr.operations.api

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- Projection formula for a rational Chern polynomial of a vector bundle pulled back along a proper morphism. -/
theorem chernEvalProjection (C : ChowSituation.{u}) {T Y : Scheme.{u}}
    (sT : T ⟶ C.S) [LocallyOfFiniteType sT] (sY : Y ⟶ C.S) [LocallyOfFiniteType sY]
    (v : T ⟶ Y) [IsProper v] (hv : v ≫ sY = sT) (G : Y.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} G]
    {r : ℕ} [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      ((Scheme.Modules.pullback v).obj G) r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} ((Scheme.Modules.pullback v).obj G)]
    (P : MvPolynomial (Fin r) ℚ) (m : ℕ) (ξ : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) :
    rationalProperChowPushforward C sT sY (f := v) hv
      (totalCap C sT m (chernEval C sT ((Scheme.Modules.pullback v).obj G) P) ξ) =
    totalCap C sY m (chernEval C sY G P)
      (rationalProperChowPushforward C sT sY (f := v) hv ξ) := by
  rw [totalCap_eq, totalCap_eq, chernEval_eq, chernEval_eq]
  simp only [map_sum, LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    AddMonoidHom.coe_toIntLinearMap]
  refine Finset.sum_congr rfl fun n _ => ?_
  let Q : Stacks.AlgebraicGeometry.ChernPolynomial :=
    MvPolynomial.monomial (n.mapDomain fun i => some (Nat.succPNat i.val)) 1
  have hr := res_chernPolynomialClass_of_rank C sY G v hv r Q
  rw [← chernPolynomialClass_eq_ofRank C sT _ r Q] at hr
  have hcomp := (TotalChowClass.res_apply_eq_chowCohomologyRestrictionOfEq C sT sY hv
    (chernPolynomialClass C sY G Q) m).symm.trans (congrFun hr m)
  have hproj := congrArg (fun L => L ξ)
    (rationalProperChowPushforward_comp_rationalChowCap C sT sY hv (m : ℤ)
      ((P.coeff n) ⊗ₜ[ℤ] (chernPolynomialClass C sY G Q) m))
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap, hcomp] at hproj
  exact hproj

end HodgeAtoms.SchemeGRR
