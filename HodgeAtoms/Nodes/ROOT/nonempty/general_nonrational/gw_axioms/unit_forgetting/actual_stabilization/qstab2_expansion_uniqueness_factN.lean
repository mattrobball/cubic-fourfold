module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1c_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1c_generate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L4_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_filtered
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L3_pole
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_target_factor
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import StacksFrontier.AlgebraicGeometry.Properties.QuasiAffine
public import StacksFrontier.AlgebraicGeometry.Morphisms.ConstantOnFibres
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.FieldTheory.IsAlgClosed.Basic

public noncomputable section

open Polynomial
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-! ## (N1) A polynomial with at most a simple pole at infinity has degree at most one. -/

/-- The reverse polynomial `f.reverse` evaluates at `t ≠ 0` to `t ^ deg f * f(t⁻¹)`. -/
theorem eval_reverse_of_ne_zero {k : Type u} [Field k] (f : k[X]) {t : k} (ht : t ≠ 0) :
    f.reverse.eval t = t ^ f.natDegree * f.eval t⁻¹ := by
  haveI : Invertible t := invertibleOfNonzero ht
  have h := Polynomial.eval₂_reverse_mul_pow (R := k) (S := k) (RingHom.id k) t⁻¹ f
  have h' : f.reverse.eval t * t⁻¹ ^ f.natDegree = f.eval t⁻¹ := by
    have hi : (⅟ (t⁻¹) : k) = t := by rw [invOf_eq_inv, inv_inv]
    rw [hi] at h
    simpa using h
  have htl := congrArg (· * t ^ f.natDegree) h'
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, mul_one] at htl
  exact htl.trans (mul_comm _ _)

/-- **N1.** A polynomial `f ∈ k[T]` over an infinite field `k` admitting a polynomial `q` with
`q(t) = f(t⁻¹) · t` for every `t ≠ 0` has degree at most one. This is the algebraic form of
"`f` has at most a simple pole at infinity". -/
theorem polynomial_natDegree_le_one_of_eval_inv {k : Type u} [Field k] [Infinite k]
    (f q : k[X]) (h : ∀ t : k, t ≠ 0 → q.eval t = f.eval t⁻¹ * t) : f.natDegree ≤ 1 := by
  by_contra hdeg
  push Not at hdeg
  set d := f.natDegree with hd
  have hrev : ∀ t : k, t ≠ 0 → f.reverse.eval t = q.eval t * t ^ (d - 1) := by
    intro t ht
    rw [eval_reverse_of_ne_zero f ht]
    have h1 := h t ht
    have h2 : d = (d - 1) + 1 := by omega
    have h3 : (f.eval t⁻¹ * t) * t ^ (d - 1) = t ^ d * f.eval t⁻¹ := by
      rw [h2, pow_succ]
      have hsub : d - 1 + 1 - 1 = d - 1 := Nat.add_sub_cancel _ _
      rw [hsub]
      ring
    rw [← h3, h1]
  have hlead : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro hf0; rw [hf0] at hd; simp at hd; omega)
  have hconst : f.reverse.coeff 0 = f.leadingCoeff := coeff_zero_reverse f
  have hpoly : f.reverse = q * X ^ (d - 1) := by
    have hzero : ∀ t : k, (X * (f.reverse - q * X ^ (d - 1))).eval t = 0 := by
      intro t
      by_cases ht : t = 0
      · subst ht; simp
      · rw [eval_mul, eval_X, eval_sub, eval_mul, eval_X_pow, hrev t ht, sub_self, mul_zero]
    have heq : X * (f.reverse - q * X ^ (d - 1)) = 0 :=
      Polynomial.funext fun t => by rw [eval_zero]; exact hzero t
    have := (mul_eq_zero.mp heq).resolve_left X_ne_zero
    exact sub_eq_zero.mp this
  have hlow : (q * X ^ (d - 1)).coeff 0 = 0 := by
    rw [coeff_mul_X_pow']
    rw [ite_eq_right (by omega : ¬ d - 1 ≤ 0)]
  rw [← hpoly] at hlow
  rw [hconst] at hlow
  exact absurd hlow hlead

end HodgeAtoms
