module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.RCLike.Real

public section

open Topology Filter

namespace HodgeAtoms

/-- Let `q` be a continuous function on a finite-dimensional real normed space `V`, homogeneous of
degree two, and let `L a : V → Y` be continuous linear maps depending continuously on a point `a`
of a topological space. If `q` is negative on the nonzero vectors of the kernel of `L a₀`, then
for all `a` near `a₀` it is negative on the nonzero vectors of the kernel of `L a`. -/
@[blueprint "nl_eventually_neg_of_ker"]
theorem eventually_neg_of_ker {A V Y : Type*} [TopologicalSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : V → ℝ) (hq : Continuous q) (hq2 : ∀ (c : ℝ) (v : V), q (c • v) = c ^ 2 * q v)
    (L : A → V →L[ℝ] Y) (hL : Continuous L) (a₀ : A)
    (h₀ : ∀ v : V, v ≠ 0 → L a₀ v = 0 → q v < 0) :
    ∀ᶠ a in 𝓝 a₀, ∀ v : V, v ≠ 0 → L a v = 0 → q v < 0 := by
  have hsphere : ∀ᶠ a in 𝓝 a₀, ∀ v ∈ Metric.sphere (0 : V) 1, L a v = 0 → q v < 0 := by
    refine (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually ?_
    intro v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hcont : Continuous fun z : A × V => L z.1 z.2 :=
      isBoundedBilinearMap_apply.continuous.comp
        ((hL.comp continuous_fst).prodMk continuous_snd)
    by_cases hLv : L a₀ v = 0
    · have hneg : ∀ᶠ z : A × V in 𝓝 (a₀, v), q z.2 < 0 :=
        (hq.comp continuous_snd).continuousAt.eventually_lt continuousAt_const (h₀ v hv0 hLv)
      exact hneg.mono fun z hz _ => hz
    · have hne : ∀ᶠ z : A × V in 𝓝 (a₀, v), L z.1 z.2 ≠ 0 :=
        hcont.continuousAt.eventually_ne hLv
      exact hne.mono fun z hz h => absurd h hz
  refine hsphere.mono fun a ha v hv hLv => ?_
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
    simp [norm_smul, hnorm]
  have hlt := ha _ hu (by rw [map_smul, hLv, smul_zero])
  rw [hq2] at hlt
  have hpos : 0 < (‖v‖⁻¹) ^ 2 := by positivity
  exact neg_of_mul_neg_right hlt hpos.le

end HodgeAtoms
