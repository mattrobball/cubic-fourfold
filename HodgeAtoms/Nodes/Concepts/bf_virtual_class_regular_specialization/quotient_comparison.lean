module

public import TauCeti.RingTheory.Ideal.AssociatedGraded.SymmetricAlgebra
import StacksFrontier.CategoryTheory.Sites.Modules.NaiveCotangentSections

public section

namespace HodgeAtoms.Stack

/-- Change from sections on the centre to quotient coordinates, including
the conormal term, preserving the comparison on kernels and cokernels. -/
theorem regularSpecialization_quotientComparison
    {P S A B M N : Type} [CommRing P] [CommRing S] (I : Ideal P)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [AddCommGroup N]
    [Module S A] [Module S B] [Module S M] [Module S N]
    (k : (P ⧸ I) ≃+* S) (e : I.Cotangent ≃+ M)
    (he : ∀ (r : P) x, e (r • x) = k (Ideal.Quotient.mk I r) • e x)
    (δ : A →ₗ[S] B) (d : M →ₗ[S] N) (u : A →ₗ[S] M) (v : B →ₗ[S] N)
    (comm : ∀ x, v (δ x) = d (u x))
    (ker : ∀ y, d y = 0 → ∃ x, δ x = 0 ∧ u x = y)
    (inj : ∀ z, v z ∈ LinearMap.range d → z ∈ LinearMap.range δ)
    (surj : ∀ y, ∃ z, v z - y ∈ LinearMap.range d) :
    letI := Module.compHom A k.toRingHom
    letI := Module.compHom B k.toRingHom
    letI := Module.compHom N k.toRingHom
    ∃ (δ' : A →ₗ[P ⧸ I] B) (d' : I.Cotangent →ₗ[P ⧸ I] N)
      (u' : A →ₗ[P ⧸ I] I.Cotangent) (v' : B →ₗ[P ⧸ I] N),
      (∀ x, δ' x = δ x) ∧ (∀ y, d' y = d (e y)) ∧
      (∀ x, e (u' x) = u x) ∧ (∀ y, v' y = v y) ∧
      (∀ x, v' (δ' x) = d' (u' x)) ∧
      (∀ y, d' y = 0 → ∃ x, δ' x = 0 ∧ u' x = y) ∧
      (∀ z, v' z ∈ LinearMap.range d' → z ∈ LinearMap.range δ') ∧
      (∀ y, ∃ z, v' z - y ∈ LinearMap.range d') := by
  letI := Module.compHom A k.toRingHom
  letI := Module.compHom B k.toRingHom
  letI := Module.compHom M k.toRingHom
  letI := Module.compHom N k.toRingHom
  let l : I.Cotangent ≃ₗ[P ⧸ I] M :=
    { e with
      map_smul' := by
        intro r x
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
        rw [Stacks.Sites.Conormal.quotient_mk_smul_cotangent]
        exact he t x }
  let δ' : A →ₗ[P ⧸ I] B := { δ.toAddMonoidHom with map_smul' := fun r x => δ.map_smul (k r) x }
  let d' : M →ₗ[P ⧸ I] N := { d.toAddMonoidHom with map_smul' := fun r x => d.map_smul (k r) x }
  let u' : A →ₗ[P ⧸ I] M := { u.toAddMonoidHom with map_smul' := fun r x => u.map_smul (k r) x }
  let v' : B →ₗ[P ⧸ I] N := { v.toAddMonoidHom with map_smul' := fun r x => v.map_smul (k r) x }
  refine ⟨δ', d'.comp l.toLinearMap, l.symm.toLinearMap.comp u', v', fun _ => rfl,
    fun _ => rfl, fun x => l.apply_symm_apply (u x), fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x
    change v (δ x) = d (l (l.symm (u x)))
    rw [l.apply_symm_apply, comm]
  · intro y hy
    obtain ⟨x, hx, h⟩ := ker (l y) hy
    exact ⟨x, hx, l.symm_apply_eq.mpr h⟩
  · rintro z ⟨y, hy⟩
    obtain ⟨x, hx⟩ := inj z ⟨l y, hy⟩
    exact ⟨x, hx⟩
  · intro y
    obtain ⟨z, x, h⟩ := surj y
    refine ⟨z, l.symm x, ?_⟩
    change d (l (l.symm x)) = v z - y
    rw [l.apply_symm_apply, h]

end HodgeAtoms.Stack
