module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_operator
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse
import HodgeAtoms.Nodes.«def».scheme_grr.nodal_operator.api
import HodgeAtoms.Nodes.«def».scheme_grr.node_operators
import HodgeAtoms.Nodes.«def».scheme_grr.bundle_recursion
import HodgeAtoms.Nodes.«def».scheme_grr.nodal_branch
import HodgeAtoms.Nodes.«def».scheme_grr.nodal_log
import HodgeAtoms.Nodes.«def».scheme_grr.line_vanishing
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import Mathlib.Tactic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The Todd class of a nodal curve computed from its embedding is the nodal operator. -/
@[blueprint "scheme_grr.nodal_todd"]
theorem nodalTodd {r m : ℕ} (D : NodalResolution X r m) [CompactSpace X] (g : Y ⟶ X)
    [LocallyOfFiniteType g] [CompactSpace Y]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj D.dualizing)]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj D.normal)]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj D.hyper)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)] (k : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        totalCap C (g ≫ sX) p.1 (chernEval C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.normal)
            ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r p.1)) *
          totalCap C (g ≫ sX) p.2 (chernEval C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.hyper)
            ((bernoulli'PowerSeries ℚ ^ m).multiplicativeSequence 1 p.2)) =
      nodalOperator C sX D g k := by
  have := D.closed
  have rW := @isFiniteLocallyFreeOfRank_pullback_obj _ _ g D.dualizing 1 D.dualizing_rank
  have rL := @isFiniteLocallyFreeOfRank_pullback_obj _ _ g D.hyper 1 D.hyper_rank
  have rN := @isFiniteLocallyFreeOfRank_pullback_obj _ _ g D.normal r D.normal_rank
  obtain ⟨eU⟩ := nodal_dualizing_unit D g
  obtain ⟨h0, hrec⟩ := bundle_todd_recursion C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.normal)
    ((Scheme.Modules.pullback g).obj D.hyper) r m _ fun _ => rfl
  have main := node_operators _ _ _ (nodal_branch_commute C sX D g) _ _
    (nodal_selfIntersection C sX D g)
    (lineCap_comp_push C (g ≫ sX) _ (pullback.snd D.inc g) _ _ eU)
    (regularGysinAlong_comp_lineCap C sX D.inc D.regular g _ eU) _ h0 (fun k => by
      rw [hrec k]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine congrArg (· * _) ?_
      rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
      · rw [h0, toddLog_zero, zero_smul, zero_smul]
      · exact congrArg (toddLog p.1 • ·) (nodal_logCharacter C sX D g p.1 hpos.ne')) k
  refine main.trans ?_
  rw [nodalOperator_eq]
  refine congrArg (· + _) ?_
  rw [← neg_one_smul ℚ (lineCap C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.dualizing)),
    smul_pow, smul_smul, bernoulli]
  congr 1
  ring

end HodgeAtoms.SchemeGRR
