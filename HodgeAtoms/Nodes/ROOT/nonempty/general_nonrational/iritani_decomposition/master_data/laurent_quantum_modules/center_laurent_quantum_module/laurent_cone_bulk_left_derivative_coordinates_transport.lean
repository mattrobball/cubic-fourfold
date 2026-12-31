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
/-- Transport of the two raw coordinate laws along an algebra map: if `L` extends `D` along
`ι`, and `D` kills `x ⊗ 1` and takes Kronecker values on bulk generators, then `L` does the
same on the images under `ι`. No completion data. -/
@[blueprint "laurent_cone_bulk_left_derivative_coordinates_transport"]
theorem laurentConeBulkLeftDerivativeCoordinatesTransport
    {S : Type} [CommRing S] [Algebra ℂ S]
    {C : Type} [AddCommMonoid C]
    {d : {a : ℕ // 0 < a} → ℕ}
    {U : Type} [Ring U] [Algebra ℂ U]
    (ι : TensorProduct ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d) →ₐ[ℂ] U)
    (D : {k : ℕ // 0 < k} →
        (TensorProduct ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))
          (NatBulkSuperPolynomialAlgebra ℂ d)) →ₗ[ℂ]
        (TensorProduct ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))
          (NatBulkSuperPolynomialAlgebra ℂ d)))
    (L : {k : ℕ // 0 < k} → U →ₗ[ℂ] U)
    (hext : ∀ k x, L k (ι x) = ι (D k x))
    (hkill : ∀ k (x : TensorProduct ℂ S (AddMonoidAlgebra ℂ C)),
      D k (x ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) = 0)
    (hgen : ∀ k l, D k (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d l) = if k = l then 1 else 0) :
    (∀ k (x : TensorProduct ℂ S (AddMonoidAlgebra ℂ C)),
      L k (ι (x ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d))) = 0) ∧
    (∀ k l, L k (ι (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d l)) = if k = l then 1 else 0) := by
  have h1 := RingHom.map_one ι.toRingHom
  have h0 := RingHom.map_zero ι.toRingHom
  have delta : ∀ {A B : Type} [Zero A] [One A] [Zero B] [One B] (f : A → B),
      f 0 = 0 → f 1 = 1 →
      ∀ k l : {n : ℕ // 0 < n}, f (if k = l then 1 else 0) = if k = l then 1 else 0 := by
    intros; split <;> assumption
  refine ⟨?_, ?_⟩
  · intro k x
    exact (hext k _).trans ((congrArg (fun t => ι t) (hkill k x)).trans h0)
  · intro k l
    exact (hext k _).trans ((congrArg (fun t => ι t) (hgen k l)).trans (delta ι h0 h1 k l))

end HodgeAtoms
