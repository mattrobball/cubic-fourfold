module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup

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

local notation "Hᵀ" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
  [ContinuousSMul ℂˣ Y] (k : ℕ) => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)


/-- The sign involution of `H_T^*(Y; ℂ)`: the graded sign that negates the classes of odd degree,
as a complex linear map. -/
def borelDegreeSign (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    BorelCohomologyRing Y ℂ →ₗ[ℂ] BorelCohomologyRing Y ℂ :=
  { gradedSign (F := Hᵀ Y) Odd with
    map_smul' := fun c x => by
      refine DFinsupp.ext fun k => ?_
      change (DirectSum.map (fun k => if Odd k then negAddMonoidHom else AddMonoidHom.id (Hᵀ Y k))
          (c • (x : ⨁ k, Hᵀ Y k))) k =
        c • (DirectSum.map (fun k => if Odd k then negAddMonoidHom else AddMonoidHom.id (Hᵀ Y k))
          (x : ⨁ k, Hᵀ Y k)) k
      rw [DirectSum.map_apply, DirectSum.map_apply, DirectSum.smul_apply]
      by_cases hk : Odd k
      · rw [ite_eq_left hk]
        exact (smul_neg c _).symm
      · rw [ite_eq_right hk]
        rfl }










end Bilinear

end HodgeAtoms.EquivariantLoop
