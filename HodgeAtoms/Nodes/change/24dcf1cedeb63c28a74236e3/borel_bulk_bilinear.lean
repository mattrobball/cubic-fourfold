module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_degree_piece_public.gradedTensorDegreePiece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.borelBulkBilinear
public import Mathlib.CategoryTheory.Action.Basic

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

open BlowupCoefficientRings NativeFilteredGradedModuleCompletion

section Tensor

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {A : Type} [AddCommGroup A] [Module ℂ A] (p : ℤ → Submodule ℂ A)


/-- The total-degree-`w` part of a graded tensor product is contained in a submodule as soon as
its pure tensors of homogeneous elements are. -/
theorem gradedTensorDegreePiece_le (w : ℤ) (S : Submodule ℂ ((⨁ n, V n) ⊗[ℂ] A))
    (h : ∀ (n : ℕ) (a : V n) (q : A), q ∈ p (w - n) → DirectSum.lof ℂ ℕ V n a ⊗ₜ[ℂ] q ∈ S) :
    gradedTensorDegreePiece (V := V) p w ≤ S := by
  refine iSup_le fun n => ?_
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul a q => rw [TensorProduct.map_tmul]; exact h n a q q.2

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



/-- The sign involution on a homogeneous class. -/
theorem borelDegreeSign_lof (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (k : ℕ) (a : borelCohomology (ModuleCat.of ℂ ℂ) Y k) :
    borelDegreeSign Y (DirectSum.lof ℂ ℕ (Hᵀ Y) k a) =
      ((-1 : ℂ) ^ k) • DirectSum.lof ℂ ℕ (Hᵀ Y) k a := by
  change gradedSign (F := Hᵀ Y) Odd (DirectSum.of (Hᵀ Y) k a) = _
  rw [gradedSign, DirectSum.map_of]
  by_cases hk : Odd k
  · rw [ite_eq_left hk, hk.neg_one_pow, neg_one_smul]
    exact map_neg _ a
  · rw [ite_eq_right hk, (Nat.not_odd_iff_even.1 hk).neg_one_pow, one_smul]
    rfl

variable
  (h : BorelCohomologyRing Y₁ ℂ →ₗ[ℂ] BorelCohomologyRing Y₂ ℂ →ₗ[ℂ] BorelCohomologyRing Y₃ ℂ)
  (c : ℤ) (hh : BorelShiftsDegree h c) (d : {a : ℕ // 0 < a} → ℕ)


/-- The value of the extended bilinear map on pure tensors. -/
theorem borelBulkBilinear_tmul (a : BorelCohomologyRing Y₁ ℂ) (b : BorelCohomologyRing Y₂ ℂ)
    (p q : ConeBulkSuperPoly ℂ d) :
    borelBulkBilinear h d (a ⊗ₜ p) (b ⊗ₜ q) =
      h a b ⊗ₜ (((2⁻¹ : ℂ) • (p + coneBulkSuperParityMap ℂ d p)) * q) +
        h a (borelDegreeSign Y₂ b) ⊗ₜ
          (((2⁻¹ : ℂ) • (p - coneBulkSuperParityMap ℂ d p)) * q) :=
  rfl






end Bilinear

end HodgeAtoms.EquivariantLoop
