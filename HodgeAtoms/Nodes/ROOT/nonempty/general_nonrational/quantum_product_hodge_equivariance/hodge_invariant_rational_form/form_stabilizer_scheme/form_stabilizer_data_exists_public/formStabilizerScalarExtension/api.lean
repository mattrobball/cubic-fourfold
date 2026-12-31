module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The scalar extension of a rational multilinear form, evaluated on pure tensors
`1 ⊗ₜ[ℚ] v j`, is the image under `algebraMap ℚ K` of the rational value. -/
theorem formStabilizerScalarExtension_one_tmul {n : ℕ} {H : Type*}
    [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ)
    (K : Type) [Field K] [Algebra ℚ K] (v : Fin n → H) :
    formStabilizerScalarExtension F K (fun j => (1 : K) ⊗ₜ[ℚ] v j) =
      algebraMap ℚ K (F v) := by
  classical
  have hexpandQ : ∀ (Phi : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ)
      (ee : Module.Basis (Fin (Module.finrank ℚ H)) ℚ H) (w : Fin n → H),
      Phi w = ∑ a : Fin n → Fin (Module.finrank ℚ H),
        (∏ j, ee.coord (a j) (w j)) • Phi (fun j => ee (a j)) := by
    intro Phi ee w
    have hw : w = fun j => ∑ k, ee.coord k (w j) • ee k := by
      funext j
      simp only [Module.Basis.coord_apply]
      exact (ee.sum_repr (w j)).symm
    have step1 : Phi w = ∑ a : Fin n → Fin (Module.finrank ℚ H),
        Phi (fun j => ee.coord (a j) (w j) • ee (a j)) := by
      have h2 : Phi w = Phi (fun j => ∑ k, ee.coord k (w j) • ee k) := congrArg Phi hw
      rw [h2, MultilinearMap.map_sum]
    rw [step1]
    apply Finset.sum_congr rfl
    intro a _
    exact MultilinearMap.map_smul_univ Phi (fun j => ee.coord (a j) (w j)) (fun j => ee (a j))
  have hcoord : ∀ (a : Fin n → Fin (Module.finrank ℚ H)) (j : Fin n),
      (Algebra.TensorProduct.basis K (Module.finBasis ℚ H)).coord (a j)
          ((1 : K) ⊗ₜ[ℚ] v j) =
        algebraMap ℚ K ((Module.finBasis ℚ H).coord (a j) (v j)) := by
    intro a j
    rw [Module.Basis.coord_apply, Algebra.TensorProduct.basis_repr_tmul]
    simp [Finsupp.mapRange_apply, Module.Basis.coord_apply]
  calc formStabilizerScalarExtension F K (fun j => (1 : K) ⊗ₜ[ℚ] v j)
      = ∑ a : Fin n → Fin (Module.finrank ℚ H),
          (∏ j, (Algebra.TensorProduct.basis K (Module.finBasis ℚ H)).coord (a j)
              ((1 : K) ⊗ₜ[ℚ] v j)) •
            algebraMap ℚ K (F fun j => (Module.finBasis ℚ H) (a j)) := by
        rw [formStabilizerScalarExtension.eq_def]
        simp only [FunLike.coe_sum, Finset.sum_apply,
          MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply]
    _ = ∑ a : Fin n → Fin (Module.finrank ℚ H),
          (∏ j, algebraMap ℚ K ((Module.finBasis ℚ H).coord (a j) (v j))) •
            algebraMap ℚ K (F fun j => (Module.finBasis ℚ H) (a j)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.prod_congr rfl (fun j _ => hcoord a j)]
    _ = algebraMap ℚ K (∑ a : Fin n → Fin (Module.finrank ℚ H),
          (∏ j, (Module.finBasis ℚ H).coord (a j) (v j)) •
            F (fun j => (Module.finBasis ℚ H) (a j))) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [smul_eq_mul, smul_eq_mul, map_mul, map_prod]
    _ = algebraMap ℚ K (F v) := by
        congr 1
        exact (hexpandQ F (Module.finBasis ℚ H) v).symm

end HodgeAtoms
