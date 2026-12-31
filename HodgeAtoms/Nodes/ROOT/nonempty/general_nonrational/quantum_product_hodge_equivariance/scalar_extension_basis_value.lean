module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- For a field `K` over `ℚ`, the scalar extension of a rational multilinear form, evaluated on base-changed basis vectors,
is the base change of the rational value. -/
@[blueprint "scalar_extension_basis_value"]
theorem scalarExtension_basis_value
    (K : Type) [Field K] [Algebra ℚ K]
    {H : Type u} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ H) (n : ℕ)
    (F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ) (u : Fin n → ι) :
    formStabilizerScalarExtension F K (fun t => (b.baseChange K) (u t)) =
      algebraMap ℚ K (F fun t => b (u t)) := by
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
  have hcoordF : ∀ (a : Fin n → Fin (Module.finrank ℚ H)) (j : Fin n),
      (Algebra.TensorProduct.basis K (Module.finBasis ℚ H)).coord (a j)
          ((b.baseChange K) (u j)) =
        algebraMap ℚ K ((Module.finBasis ℚ H).coord (a j) (b (u j))) := by
    intro a j
    rw [Module.Basis.baseChange_apply, Module.Basis.coord_apply,
      Algebra.TensorProduct.basis_repr_tmul]
    simp [Finsupp.mapRange_apply, Module.Basis.coord_apply]
  calc formStabilizerScalarExtension F K (fun t => (b.baseChange K) (u t))
      = ∑ a : Fin n → Fin (Module.finrank ℚ H),
          (∏ j, (Algebra.TensorProduct.basis K (Module.finBasis ℚ H)).coord (a j)
              ((b.baseChange K) (u j))) •
            algebraMap ℚ K (F fun j => (Module.finBasis ℚ H) (a j)) := by
        unfold formStabilizerScalarExtension
        simp only [FunLike.coe_sum, Finset.sum_apply,
          MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply]
    _ = ∑ a : Fin n → Fin (Module.finrank ℚ H),
          (∏ j, algebraMap ℚ K ((Module.finBasis ℚ H).coord (a j) (b (u j)))) •
            algebraMap ℚ K (F fun j => (Module.finBasis ℚ H) (a j)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.prod_congr rfl (fun j _ => hcoordF a j)]
    _ = algebraMap ℚ K (∑ a : Fin n → Fin (Module.finrank ℚ H),
          (∏ j, (Module.finBasis ℚ H).coord (a j) (b (u j))) •
            F (fun j => (Module.finBasis ℚ H) (a j))) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [smul_eq_mul, smul_eq_mul, map_mul, map_prod]
    _ = algebraMap ℚ K (F fun j => b (u j)) := by
        congr 1
        exact (hexpandQ F (Module.finBasis ℚ H) (fun j => b (u j))).symm

end HodgeAtoms
