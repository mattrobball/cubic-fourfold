module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.injective
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- On a fixed component the zero rational loop has only the zero expansion. -/
theorem borelLoopExpansionAtInfinity_zero_coeff_of_trivial
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    {a : ℤ → BorelCohomologyRing Y ℂ} (ha : BorelLoopExpansionAtInfinity Y ℂ 0 a) :
    ∀ i, a i = 0 := by
  obtain ⟨hb, s, p, hinj, he, hc⟩ := (borelLoopExpansionAtInfinity_iff Y ℂ 0 a).mp ha
  have hs : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s.val *
      Localization.mk 1 s = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self s
  have hp : p = 0 := by
    apply borelLoopToRational_injective Y htriv
    rw [map_zero, borelLoopToRational_apply]
    have h := congrArg (fun v : LocalizedBorelLoopCohomology Y ℂ => s.val • v) he.symm
    change s.val • (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p) = s.val •
      (0 : LocalizedBorelLoopCohomology Y ℂ) at h
    rw [smul_zero, TensorProduct.smul_tmul', Algebra.smul_def, hs] at h
    exact h
  apply hinj a hb
  intro i
  rw [hc i, hp, Polynomial.coeff_zero, ite_self]

end HodgeAtoms
