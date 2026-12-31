module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Etale.Weakly
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleLocalRingFibreProduct

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Weak étaleness of the map `A' ⊗[A] B → B'` of a commutative square of rings may be checked
after replacing the four rings by isomorphic rings, with the two factors exchanged. -/
@[blueprint "weakly_etale_tensor_transport"]
theorem weaklyEtale_tensor_transport {A B A' B' RS RX RV RU : Type*} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [CommRing RS] [CommRing RX] [CommRing RV] [CommRing RU]
    [Algebra A B] [Algebra A A'] [Algebra RS RX] [Algebra RS RV]
    (β : B →+* B') (ρ : A' →+* B') (b : RX →+* RU) (r : RV →+* RU)
    (εS : A ≃+* RS) (εX : B ≃+* RX) (εV : A' ≃+* RV) (εU : B' ≃+* RU)
    (hβ : ∀ y, εU (β y) = b (εX y)) (hρ : ∀ a, εU (ρ a) = r (εV a))
    (hB : ∀ a, εX (algebraMap A B a) = algebraMap RS RX (εS a))
    (hA' : ∀ a, εV (algebraMap A A' a) = algebraMap RS RV (εS a))
    (H : ∀ φ : RX ⊗[RS] RV →+* RU, φ.comp Algebra.TensorProduct.includeLeftRingHom = b →
      φ.comp Algebra.TensorProduct.includeRight.toRingHom = r →
        @Algebra.WeaklyEtale _ _ _ _ φ.toAlgebra)
    (ψ : A' ⊗[A] B →+* B') (h₁ : ∀ a, ψ (a ⊗ₜ[A] 1) = ρ a) (h₂ : ∀ y, ψ (1 ⊗ₜ[A] y) = β y) :
    @Algebra.WeaklyEtale _ _ _ _ ψ.toAlgebra := by
  let t : B ⊗[A] A' ≃+* RX ⊗[RS] RV :=
    Stacks.AlgebraicGeometry.Space.tensorRingCongr εS εX εV hB hA'
  let c : B ⊗[A] A' ≃+* A' ⊗[A] B := (Algebra.TensorProduct.comm A B A').toRingEquiv
  have ht : ∀ (x : RX) (a : RV), t.symm (x ⊗ₜ[RS] a) = εX.symm x ⊗ₜ[A] εV.symm a :=
    Stacks.AlgebraicGeometry.Space.tensorRingCongr_symm_tmul εS εX εV hB hA'
  have hc : ∀ (x : B) (a : A'), c (x ⊗ₜ[A] a) = a ⊗ₜ[A] x :=
    fun _ _ => rfl
  refine Stacks.AlgebraicGeometry.Space.weaklyEtale_of_comp_ringEquiv ψ (t.symm.trans c) εU ?_
  refine H _ (RingHom.ext fun x => ?_) (RingHom.ext fun a => ?_)
  · change εU (ψ (c (t.symm (x ⊗ₜ[RS] 1)))) = b x
    rw [ht, hc, map_one, h₂, hβ, εX.apply_symm_apply]
  · change εU (ψ (c (t.symm (1 ⊗ₜ[RS] a)))) = r a
    rw [ht, hc, map_one, h₁, hρ, εV.apply_symm_apply]

end HodgeAtoms
