module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.smooth
import SymplecticGeometry.Topology.Compactness.Compact
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

public section

open MvPolynomial
open scoped Topology

namespace HodgeAtoms

/-- **Smoothness of a projective hypersurface is an open condition.** Let `P j` be finitely many
homogeneous polynomials of the same positive degree. If the gradient of `∑ a₀ j • P j` has no zero
except the origin, then this holds for all coefficients close to `a₀`. -/
@[blueprint "nl_gradient_open"]
theorem eventually_exists_pderiv_ne_zero {ι J : Type*} [Fintype ι] [Fintype J] {d : ℕ}
    (P : J → MvPolynomial ι ℂ) (hP : ∀ j, (P j).IsHomogeneous (d + 1)) (a₀ : J → ℂ)
    (h₀ : ∀ x : ι → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i (∑ j, a₀ j • P j)) ≠ 0) :
    ∀ᶠ a in 𝓝 a₀, ∀ x : ι → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i (∑ j, a j • P j)) ≠ 0 := by
  let W : Set ((J → ℂ) × (ι → ℂ)) :=
    ⋃ i, {q | eval q.2 (pderiv i (∑ j, q.1 j • P j)) ≠ 0}
  have hW : IsOpen W := isOpen_iUnion fun i =>
    isOpen_ne_fun (contDiff_eval_pderiv_sum (m := 0) P i).continuous continuous_const
  have hopen := (isCompact_sphere (0 : ι → ℂ) 1).isOpen_setOfPred_forall_prodMk_mem hW
  have hmem : a₀ ∈ {a : J → ℂ | ∀ x ∈ Metric.sphere (0 : ι → ℂ) 1, (a, x) ∈ W} := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact Set.mem_iUnion.mpr (h₀ x hx0)
  filter_upwards [hopen.mem_nhds hmem] with a ha x hx
  have hn : (‖x‖ : ℂ) ≠ 0 := by simpa using hx
  have hxs : ((‖x‖ : ℂ)⁻¹ • x) ∈ Metric.sphere (0 : ι → ℂ) 1 := by
    simp [norm_smul, hx]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ha _ hxs)
  refine ⟨i, fun h => hi ?_⟩
  have hhom : (pderiv i (∑ j, a j • P j)).IsHomogeneous d := by
    have : (∑ j, a j • P j).IsHomogeneous (d + 1) :=
      IsHomogeneous.sum _ _ _ fun j _ => by
        rw [smul_eq_C_mul]
        simpa using (isHomogeneous_C ι (a j)).mul (hP j)
    simpa using MvPolynomial.IsHomogeneous.pderiv (i := i) this
  change eval ((‖x‖ : ℂ)⁻¹ • x) (pderiv i (∑ j, a j • P j)) = 0
  rw [hhom.eval_smul, h, mul_zero]

end HodgeAtoms
