module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.eval_projection
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.eval_twist
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.dual_iso
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.twist_kills

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- On the signed Koszul top cap, projection carries an arbitrary Chern polynomial of the dual Koszul bundle to the same polynomial in the normal bundle on the base. -/
theorem koszulTwistProjection (C : ChowSituation.{u}) {Z Y : Scheme.{u}} (sZ : Z ⟶ C.S)
    [LocallyOfFiniteType sZ] [CompactSpace Z] (y : Y ⟶ Z) [LocallyOfFiniteType y] [CompactSpace Y]
    (A : Z.Modules) {r : ℕ} [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} A r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} A] (N : Z.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N] (eN : N ≅ A)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback y).obj N)]
    (P : MvPolynomial (Fin r) ℚ) (m : ℕ) (k : ℤ) (a : ℚ) :
    let B := dualSheaf A
    let π := projectiveCompletionProj B
    letI := flat_projectiveCompletionProj B r
    letI := locallyOfFiniteType_projectiveCompletionProj B r
    let u := pullback.snd y π
    let v := pullback.fst y π
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
    letI := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u,u,u}
      ((Scheme.Modules.pullback u).obj (koszulModule B)) r
    let hπ := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
    ∀ (γ : chowGroup C (u ≫ π ≫ sZ) k),
      rationalProperChowPushforward C (u ≫ π ≫ sZ) (y ≫ sZ) (f := v) hπ
        (totalCap C (u ≫ π ≫ sZ) m
          (chernEval C (u ≫ π ≫ sZ) (dualSheaf ((Scheme.Modules.pullback u).obj (koszulModule B))) P)
          (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (u ≫ π ≫ sZ) j)
            (k - r) (a ⊗ₜ (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (u ≫ π ≫ sZ)
              ((Scheme.Modules.pullback u).obj (koszulModule B)) k (Fin.last r) γ)))) =
      totalCap C (y ≫ sZ) m
                (chernEval C (y ≫ sZ)
                  ((Scheme.Modules.pullback y).obj N)
                  P)
                (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (y ≫ sZ) j)
                  (k - r) (a ⊗ₜ chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - r)
          (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (u ≫ π ≫ sZ)
            ((Scheme.Modules.pullback u).obj (koszulModule B)) k (Fin.last r) γ))) := by
  let B := dualSheaf A
  let π := projectiveCompletionProj B
  let := flat_projectiveCompletionProj B r
  let := locallyOfFiniteType_projectiveCompletionProj B r
  let u := pullback.snd y π
  let v := pullback.fst y π
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
  let := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u,u,u}
      ((Scheme.Modules.pullback u).obj (koszulModule B)) r
  let hπ := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
  dsimp only
  intro γ
  let G := (Scheme.Modules.pullback y).obj N
  let H := (Scheme.Modules.pullback v).obj G
  let L := (Scheme.Modules.pullback u).obj (bundleTwist (completionModule B))
  let M := (Scheme.Modules.pullback u).obj (koszulModule B)
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} N r :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso eN.symm inferInstance
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank N r y
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank G r v
  let := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u,u,u} H r
  obtain ⟨e⟩ := koszulPullbackDualIso C sZ y A (r := r) N eN
  let β := ((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (u ≫ π ≫ sZ) M k (Fin.last r) γ
  refine (congrArg (rationalProperChowPushforward C (u ≫ π ≫ sZ) (y ≫ sZ) (f := v) hπ)
    (chernEvalTwistCap C (u ≫ π ≫ sZ) H (dualSheaf M) L e P m (k - r) a β
      (twistKillsKoszulTop C sZ y B r k γ))).trans ?_
  refine (chernEvalProjection C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ G P m _).trans ?_
  rw [rationalProperChowPushforward_of_tmul]

end HodgeAtoms.SchemeGRR
