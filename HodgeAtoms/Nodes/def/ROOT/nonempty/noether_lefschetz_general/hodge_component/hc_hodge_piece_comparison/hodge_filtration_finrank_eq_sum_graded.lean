module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.Dimension.RankNullity
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.Order.Ring.Idempotent
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms

/-- For an antitone chain of subspaces `F` of a finite-dimensional vector space over a field `K`
with `F (n + 1) = ⊥`, the dimension of `F r` is the sum over `p + q = n` with `r ≤ p` of the
dimensions of the adjacent quotients `F p / F (p + 1)`. -/
@[blueprint "hodge_filtration_finrank_eq_sum_graded"]
theorem hodgeFiltration_finrank_eq_sum_graded
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : ℕ → Submodule K V) (hF : Antitone F) (r n : ℕ) (hTop : F (n + 1) = ⊥) :
    Module.finrank K (F r) =
      ∑ i ∈ (Finset.antidiagonal n).filter (fun ij => r ≤ ij.1),
        Module.finrank K (F i.1 ⧸ (F (i.1 + 1)).comap (F i.1).subtype) := by
  classical
  let gr (p : ℕ) :=
    Module.finrank K (F p ⧸ (F (p + 1)).comap (F p).subtype)
  -- The chain indexed by `max r p` stays at `F r` until it reaches the requested truncation.
  have step (p : ℕ) : Module.finrank K (F (max r p)) =
      (if r ≤ p then gr p else 0) + Module.finrank K (F (max r (p + 1))) := by
    by_cases hp : r ≤ p
    · rw [ite_eq_left hp, max_eq_right hp, max_eq_right (by omega : r ≤ p + 1)]
      have h := ((F (p + 1)).comap (F p).subtype).finrank_quotient_add_finrank
      rw [(Submodule.comapSubtypeEquivOfLe (hF (Nat.le_succ p))).finrank_eq] at h
      exact h.symm
    · rw [ite_eq_right hp, zero_add, max_eq_left (by omega : p ≤ r),
        max_eq_left (by omega : p + 1 ≤ r)]
  have telescope (k : ℕ) :
      (∑ p ∈ Finset.range k, if r ≤ p then gr p else 0) + Module.finrank K (F (max r k)) =
        Module.finrank K (F r) := by
    induction k with
    | zero => rw [Finset.range_zero, Finset.sum_empty, zero_add, Nat.max_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc, ← step k]
      exact ih
  have hend : F (max r (n + 1)) = ⊥ := by
    have h := hF (le_max_right r (n + 1))
    rw [hTop] at h
    exact le_bot_iff.mp h
  change Module.finrank K (F r) =
    ∑ i ∈ (Finset.antidiagonal n).filter (fun ij => r ≤ ij.1), gr i.1
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h := (telescope (n + 1)).symm
  rw [hend, finrank_bot, add_zero] at h
  exact h

end HodgeAtoms
