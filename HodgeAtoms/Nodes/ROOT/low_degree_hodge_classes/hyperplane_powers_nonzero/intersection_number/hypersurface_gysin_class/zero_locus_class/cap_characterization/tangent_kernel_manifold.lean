module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Manifold.IsManifold.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.tangent_kernel

public section

open Bundle Filter Topology
open scoped Manifold

namespace HodgeAtoms

/-- Manifold form of the tangent-kernel identification: a map `i` between real manifolds
modelled on `Fin n → ℂ` and `Fin m → ℂ`, with `n + 1 = m`, whose derivative at `z` is
injective, parametrizes zeros of a section `s` of a real vector bundle with model fibre `ℂ`
along a continuous map `b`, the fibre coordinate of `s` in the trivialization at `b (i z)`
is differentiable at `i z`, and the intrinsic linearization of `s` at `i z` is surjective.
Then the range of the manifold derivative of `i` at `z` is the kernel of that linearization. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.tangent_kernel_manifold.mfderiv_range_eq_ker_section_linearization"]
theorem mfderivRangeEqKerSectionLinearization
    {n m : ℕ} (hm : n + 1 = m)
    {N M B : Type*} [TopologicalSpace N] [ChartedSpace (Fin n → ℂ) N]
    [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M]
    [TopologicalSpace B]
    {E : B → Type*} [∀ a, TopologicalSpace (E a)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [∀ a, AddCommGroup (E a)] [∀ a, Module ℝ (E a)]
    [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]
    {i : N → M} {b : M → B} {s : ∀ y, E (b y)} {z : N}
    (hb : Continuous b)
    (hi : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin m → ℂ) i z)
    (hs : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℂ)
      (fun y ↦ (trivializationAt ℂ E (b (i z)) ⟨b y, s y⟩).2) (i z))
    (hzero : ∀ w : N, s (i w) = 0)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin m → ℂ) i z))
    (hsurj : Function.Surjective
      (TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin m → ℂ) b s (i z))) :
    LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin m → ℂ) i z).toLinearMap =
      LinearMap.ker
        (TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin m → ℂ) b s (i z)).toLinearMap := by
  have hcompCLM :
      (TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin m → ℂ) b s (i z)).comp
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin m → ℂ) i z) = 0 := by
    have hcomp := TauCeti.sectionLinearization_comp hi hs
    have hzeroFun : (fun w : N ↦ s (i w)) = fun w : N ↦ (0 : E ((b ∘ i) w)) :=
      funext hzero
    rw [hzeroFun] at hcomp
    have hcont : ContinuousAt (b ∘ i) z := hb.continuousAt.comp hi.continuousAt
    rw [TauCeti.sectionLinearization_zero hcont] at hcomp
    exact hcomp.symm
  have hcomp : ∀ v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z,
      (TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin m → ℂ) b s (i z)).toLinearMap
        ((mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin m → ℂ) i z).toLinearMap v) = 0 := by
    intro v
    have h := DFunLike.congr_fun hcompCLM v
    simpa using h
  have hfin : ∀ k : ℕ, Module.finrank ℝ (Fin k → ℂ) = 2 * k := by
    intro k
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) +
        Module.finrank ℝ (E (b (i z))) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin m → ℂ) (i z)) := by
    rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace,
      VectorBundle.finrank_eq ℝ ℂ E (b (i z)), hfin n, hfin m,
      Complex.finrank_real_complex]
    omega
  have : FiniteDimensional ℝ (E (b (i z))) := VectorBundle.finiteDimensional ℝ ℂ E _
  exact rangeEqKerOfInjectiveSurjective _ _ hinj hsurj hcomp hdim

end HodgeAtoms
