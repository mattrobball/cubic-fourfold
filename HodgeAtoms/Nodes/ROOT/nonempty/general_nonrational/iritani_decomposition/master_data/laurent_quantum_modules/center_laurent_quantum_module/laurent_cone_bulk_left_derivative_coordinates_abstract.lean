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
/-- Abstract coordinate evaluation: over a coefficient algebra `S` and an arbitrary target
`U`, given only the two completed raw equations (kill on `ι (x ⊗ 1)` and Kronecker on
`ι ((1 ⊗ 1) ⊗ b_l)`), any generator-scalar pair equal to the corresponding pure tensors has
the five coordinate clauses. -/
@[blueprint "laurent_cone_bulk_left_derivative_coordinates_abstract"]
theorem laurentConeBulkLeftDerivativeCoordinatesAbstract
    {S : Type} [CommRing S] [Algebra ℂ S]
    {C : Type} [AddCommMonoid C]
    {d : {a : ℕ // 0 < a} → ℕ}
    {U : Type} [AddCommMonoid U] [Module ℂ U] [One U]
    (ι : TensorProduct ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d) → U)
    (L : {k : ℕ // 0 < k} → U →ₗ[ℂ] U)
    (z0 a0 : S)
    (g : U × U × (C → U) × ({k : ℕ // 0 < k} → U))
    (s0 : S → U)
    (hp : (g, s0) =
      ((ι (((z0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)),
        ι (((a0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)),
        fun c => ι (((1 : S) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1),
        fun k => ι (((1 : S) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)),
       fun f => ι ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)))
    (hkillL : ∀ k (x : TensorProduct ℂ S (AddMonoidAlgebra ℂ C)),
        L k (ι (x ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d))) = 0)
    (hgenL : ∀ k l, L k (ι (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d l)) = if k = l then 1 else 0) :
    let p := (g, s0)
    (∀ k, L k p.1.1 = 0) ∧ (∀ k, L k p.1.2.1 = 0) ∧
    (∀ k c, L k (p.1.2.2.1 c) = 0) ∧
    (∀ k l, L k (p.1.2.2.2 l) = if k = l then 1 else 0) ∧
    (∀ k (f : S), L k (p.2 f) = 0) := by
  classical
  let p := (g, s0)
  rw [hp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact hkillL k _
  · intro k
    exact hkillL k _
  · intro k c
    exact hkillL k _
  · intro k l
    exact hgenL k l
  · intro k f
    exact hkillL k _

end HodgeAtoms
