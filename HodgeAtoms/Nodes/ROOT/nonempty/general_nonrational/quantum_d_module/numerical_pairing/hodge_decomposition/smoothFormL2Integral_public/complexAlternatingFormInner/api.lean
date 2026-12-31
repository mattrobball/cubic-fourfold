module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_public.complexAlternatingFormInner
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_public.complexAlternatingFormInner

@[expose] public section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

section Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]


theorem complexAlternatingFormInner_apply (k : ℕ)
    (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    let R := TauCeti.alternatingFormInner V k
    let re := Complex.reCLM.compContinuousAlternatingMap
    let im := Complex.imCLM.compContinuousAlternatingMap
    complexAlternatingFormInner k α β =
      ⟨R (re α) (re β) + R (im α) (im β), R (re α) (im β) - R (im α) (re β)⟩ := by
  apply Complex.ext <;> simp [complexAlternatingFormInner]

/-- Bridge to the former definition: `complexAlternatingFormInner` is
`LinearMap.BilinForm.sesqComplexification` of `TauCeti.alternatingFormInner` applied to
`1 ⊗ Re α + i ⊗ Im α` and `1 ⊗ Re β + i ⊗ Im β`. -/
theorem complexAlternatingFormInner_eq_sesqComplexification (k : ℕ)
    (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner k α β =
      (TauCeti.alternatingFormInner V k).sesqComplexification
        ((1 : ℂ) ⊗ₜ[ℝ] Complex.reCLM.compContinuousAlternatingMap α +
          Complex.I ⊗ₜ[ℝ] Complex.imCLM.compContinuousAlternatingMap α)
        ((1 : ℂ) ⊗ₜ[ℝ] Complex.reCLM.compContinuousAlternatingMap β +
          Complex.I ⊗ₜ[ℝ] Complex.imCLM.compContinuousAlternatingMap β) := by
  rw [complexAlternatingFormInner_apply]
  simp only [map_add, LinearMap.add_apply,
    LinearMap.BilinForm.sesqComplexification_tmul_tmul, Complex.ext_iff, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  constructor <;> ring



end Pointwise

universe u v w




end HodgeAtoms
