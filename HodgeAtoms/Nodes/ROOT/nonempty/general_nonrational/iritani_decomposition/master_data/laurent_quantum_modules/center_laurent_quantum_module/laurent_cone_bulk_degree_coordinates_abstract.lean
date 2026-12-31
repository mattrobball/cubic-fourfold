module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator

public section

open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- Abstract coordinate evaluation for degree operators: over a coefficient algebra `S` and an
arbitrary module `U`, given a linear `ι` from the raw tensors to `U`, a linear `δ` on `S` with
`δ 1 = lam • 1`, and a linear `L` on `U` intertwining `ι` with `δ ⊗ id ⊗ id` on every raw input,
any generator-scalar pair equal to the explicit pure-tensor pair satisfies: `L` acts on scalars
by `δ`, the `z` and `a` generators are the scalars `z₀` and `a₀`, the scalar map is linear for
zero, negation and scalar multiplication, and `L` scales every curve generator `Q_c` and every
bulk generator `b_k` by `lam`. No topology or completion instance enters. -/
@[blueprint "laurent_cone_bulk_degree_coordinates_abstract"]
theorem laurentConeBulkDegreeCoordinatesAbstract
    {S : Type} [CommRing S] [Algebra ℂ S]
    {C : Type} [AddCommMonoid C]
    {d : {a : ℕ // 0 < a} → ℕ}
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (ι : TensorProduct ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d) →ₗ[ℂ] U)
    (δ : S →ₗ[ℂ] S) (lam : ℂ) (hδ1 : δ 1 = lam • 1)
    (L : U →ₗ[ℂ] U)
    (hL : ∀ x, L (ι x) =
      ι (TensorProduct.map (TensorProduct.map δ LinearMap.id) LinearMap.id x))
    (z0 a0 : S)
    (g : U × U × (C → U) × ({k : ℕ // 0 < k} → U))
    (s0 : S → U)
    (hp : (g, s0) =
      ((ι (((z0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)),
        ι (((a0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)),
        fun c => ι (((1 : S) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1),
        fun k => ι (((1 : S) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)),
       fun f => ι ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1))) :
    let p := (g, s0)
    (∀ f, L (p.2 f) = p.2 (δ f)) ∧
    p.1.1 = p.2 z0 ∧ p.1.2.1 = p.2 a0 ∧
    p.2 0 = 0 ∧ (∀ f, p.2 (-f) = -p.2 f) ∧
    (∀ (r : ℂ) (f : S), p.2 (r • f) = r • p.2 f) ∧
    (∀ c, L (p.1.2.2.1 c) = lam • p.1.2.2.1 c) ∧
    (∀ k, L (p.1.2.2.2 k) = lam • p.1.2.2.2 k) := by
  let p := (g, s0)
  rw [hp]
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    rw [hL]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  · simp
  · intro f
    show ι ((-f) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ] 1) =
      -ι (f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ] 1)
    rw [TensorProduct.neg_tmul, TensorProduct.neg_tmul]
    exact map_neg ι _
  · intro r f
    simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
  · intro c
    rw [hL]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hδ1,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
  · intro k
    rw [hL]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hδ1,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]

end HodgeAtoms
