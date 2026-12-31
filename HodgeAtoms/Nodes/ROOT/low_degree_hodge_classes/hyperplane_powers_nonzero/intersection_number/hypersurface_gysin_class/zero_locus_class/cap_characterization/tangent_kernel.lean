module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

open Filter Topology

namespace HodgeAtoms

/-- Linear algebra core of the tangent-kernel identification: for finite-dimensional real
vector spaces, an injective map `i` whose image lies in the kernel of a surjective map `q`
already spans that kernel when the dimensions add up -
`finrank F + finrank G = finrank E`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.tangent_kernel.range_eq_ker_of_injective_surjective"]
theorem rangeEqKerOfInjectiveSurjective
    {F E G : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (i : F →ₗ[ℝ] E) (q : E →ₗ[ℝ] G)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hcomp : ∀ v : F, q (i v) = 0)
    (hdim : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ E) :
    LinearMap.range i = LinearMap.ker q := by
  have hle : LinearMap.range i ≤ LinearMap.ker q := by
    intro y hy
    obtain ⟨v, rfl⟩ := hy
    exact hcomp v
  have hfin_i : Module.finrank ℝ (LinearMap.range i) = Module.finrank ℝ F :=
    LinearMap.finrank_range_of_inj hi
  have hfin_q : Module.finrank ℝ (LinearMap.range q) +
      Module.finrank ℝ (LinearMap.ker q) = Module.finrank ℝ E :=
    LinearMap.finrank_range_add_finrank_ker q
  have hrange_q : Module.finrank ℝ (LinearMap.range q) = Module.finrank ℝ G := by
    rw [LinearMap.range_eq_top.mpr hq, finrank_top]
  have hfin_ker : Module.finrank ℝ (LinearMap.ker q) = Module.finrank ℝ F := by omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_i, hfin_ker])

/-- Chart-level tangent-kernel identification for a zero parametrization: if `ι : F → E`
parametrizes zeros of `g : E → G` near `x` (so `g ∘ ι` vanishes near `x`), the derivative of
`ι` at `x` is injective, the derivative of `g` at `ι x` is surjective (regularity in a local
trivialization), and `finrank ℝ F + finrank ℝ G = finrank ℝ E`, then the range of the
derivative of `ι` equals the kernel of the derivative of `g`. All spaces are real, as after
restriction of scalars from the complex tangent spaces. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.tangent_kernel.zero_param_range_eq_ker"]
theorem zeroParamRangeEqKer
    {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (ι : F → E) (g : E → G) (x : F)
    (hι : DifferentiableAt ℝ ι x) (hg : DifferentiableAt ℝ g (ι x))
    (hzero : (g ∘ ι) =ᶠ[𝓝 x] fun _ => (0 : G))
    (hi : Function.Injective (fderiv ℝ ι x))
    (hq : Function.Surjective (fderiv ℝ g (ι x)))
    (hdim : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ E) :
    LinearMap.range (fderiv ℝ ι x).toLinearMap =
      LinearMap.ker (fderiv ℝ g (ι x)).toLinearMap := by
  have hcomp_deriv : (fderiv ℝ g (ι x)).comp (fderiv ℝ ι x) = 0 := by
    calc (fderiv ℝ g (ι x)).comp (fderiv ℝ ι x)
        = fderiv ℝ (g ∘ ι) x := (fderiv_comp x hg hι).symm
      _ = fderiv ℝ (fun _ => (0 : G)) x := Filter.EventuallyEq.fderiv_eq hzero
      _ = 0 := (hasFDerivAt_const (0 : G) x).fderiv
  have hcomp : ∀ v : F, (fderiv ℝ g (ι x)).toLinearMap ((fderiv ℝ ι x).toLinearMap v) = 0 := by
    intro v
    have h := DFunLike.congr_fun hcomp_deriv v
    simpa using h
  exact rangeEqKerOfInjectiveSurjective _ _ hi hq hcomp hdim

end HodgeAtoms
