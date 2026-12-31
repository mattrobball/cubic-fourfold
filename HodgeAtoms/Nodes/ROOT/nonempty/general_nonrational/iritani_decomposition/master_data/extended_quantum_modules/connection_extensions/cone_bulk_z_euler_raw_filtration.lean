module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_z_euler_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion

public section

open scoped TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

@[blueprint "cone_bulk_z_euler_raw_filtration"]
theorem coneBulkZEulerRaw_filtration
    (R : Type) [CommRing R] (M : Type) [AddCommMonoid M]
    (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : ConeBulkCompletionData R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)) M degM wt d)
    (hdata : data = coneBulkGradedCompletion R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2) M degM wt hwt d) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let SuperPoly : Type :=
      TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
    let P : Type :=
      TensorProduct R (TensorProduct R (Polynomial R) (AddMonoidAlgebra R M)) SuperPoly
    ∀ n (x : P), x ∈ data.J n → coneBulkZEulerRaw R M d x ∈ data.J n := by
  intro E O SuperPoly P
  letI : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
  let eulerPoly : Derivation R (Polynomial R) (Polynomial R) :=
    Polynomial.mkDerivation R Polynomial.X
  intro n x hx
  change x ∈ (data.J n).restrictScalars R at hx
  change coneBulkZEulerRaw R M d x ∈ (data.J n).restrictScalars R
  rw [data.J_eq n] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hxmem =>
    obtain ⟨s, m, b, rfl, hmb⟩ := hxmem
    refine Submodule.subset_span ⟨eulerPoly s, m, b, ?_, hmb⟩
    have hEq := coneBulkZEulerRaw_eq R M d
    rw [hEq]
    exact polynomialTensorEuler_apply R (AddMonoidAlgebra R M) _ s m b
  | zero =>
    exact @Eq.subst _ (fun y => y ∈ Submodule.span R _) _ _
      (map_zero (coneBulkZEulerRaw R M d)).symm (Submodule.zero_mem _)
  | add u v _ _ hu hv =>
    exact (map_add (coneBulkZEulerRaw R M d) u v) ▸ Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    exact (map_smul (coneBulkZEulerRaw R M d) c u) ▸ Submodule.smul_mem _ c hu

end HodgeAtoms
