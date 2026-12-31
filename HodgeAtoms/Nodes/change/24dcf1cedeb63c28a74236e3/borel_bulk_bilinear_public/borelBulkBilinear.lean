module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BorelShiftsDegree
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.borelDegreeSign
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

open BlowupCoefficientRings NativeFilteredGradedModuleCompletion

section Tensor

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {A : Type} [AddCommGroup A] [Module ℂ A] (p : ℤ → Submodule ℂ A)



variable {V₁ V₂ V₃ : ℕ → Type} [∀ n, AddCommGroup (V₁ n)] [∀ n, Module ℂ (V₁ n)]
  [∀ n, AddCommGroup (V₂ n)] [∀ n, Module ℂ (V₂ n)]
  [∀ n, AddCommGroup (V₃ n)] [∀ n, Module ℂ (V₃ n)]


end Tensor

section Bilinear

variable {Y₁ Y₂ Y₃ : Type} [TopologicalSpace Y₁] [MulAction ℂˣ Y₁] [ContinuousSMul ℂˣ Y₁]
  [TopologicalSpace Y₂] [MulAction ℂˣ Y₂] [ContinuousSMul ℂˣ Y₂]
  [TopologicalSpace Y₃] [MulAction ℂˣ Y₃] [ContinuousSMul ℂˣ Y₃]





variable
  (h : BorelCohomologyRing Y₁ ℂ →ₗ[ℂ] BorelCohomologyRing Y₂ ℂ →ₗ[ℂ] BorelCohomologyRing Y₃ ℂ)
  (c : ℤ) (hh : BorelShiftsDegree h c) (d : {a : ℕ // 0 < a} → ℕ)

/-- A bilinear map of Borel cohomology groups extended to bulk polynomial coefficients with the
Koszul rule `(α ⊗ p, β ⊗ q) ↦ (-1)^{|p||β|} h(α, β) ⊗ p q`. The even and odd parts of `p` are
`(p ± ε p) / 2` for the parity involution `ε` of the bulk superalgebra, and the odd part is paired
with the image of `β` under the sign `(-1)^k` in degree `k`. -/
def borelBulkBilinear :
    (BorelCohomologyRing Y₁ ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d) →ₗ[ℂ]
      (BorelCohomologyRing Y₂ ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d) →ₗ[ℂ]
        (BorelCohomologyRing Y₃ ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d) :=
  TensorProduct.map₂ h ((LinearMap.mul ℂ (ConeBulkSuperPoly ℂ d)).comp
      ((2⁻¹ : ℂ) • (LinearMap.id + coneBulkSuperParityMap ℂ d))) +
    TensorProduct.map₂ (h.compl₂ (borelDegreeSign Y₂))
      ((LinearMap.mul ℂ (ConeBulkSuperPoly ℂ d)).comp
        ((2⁻¹ : ℂ) • (LinearMap.id - coneBulkSuperParityMap ℂ d)))







end Bilinear

end HodgeAtoms.EquivariantLoop
