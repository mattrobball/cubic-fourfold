module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_public.complexAlternatingFormInner
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_public.complexAlternatingFormInner.api

@[expose] public section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

section Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]




/-- In an orthonormal basis the Hermitian pairing is the coordinate inner product over
increasing tuples. -/
theorem complexAlternatingFormInner_eq_sum {m k : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner k α β =
      ∑ s : powersetCard (Fin m) k, star (α (b ∘ powersetCard.ofFinEmbEquiv.symm s)) *
        β (b ∘ powersetCard.ofFinEmbEquiv.symm s) := by
  rw [complexAlternatingFormInner_apply]
  simp only [TauCeti.alternatingFormInner_eq_sum b]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  · simp only [Complex.im_sum, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring

end Pointwise

universe u v w




end HodgeAtoms
