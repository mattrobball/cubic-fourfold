module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stabilized_conormal
public import TauCeti.RingTheory.Ideal.AssociatedGraded.SymmetricAlgebra
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Prod
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

public section

set_option autoImplicit false
open scoped TensorProduct

namespace HodgeAtoms

/-- Apply a quotient on one factor after a surjective change of linear coordinates. -/
theorem exists_stabilizedSymmetricQuotient {R : Type*} {A : Type*} {B : Type*} {D : Type*} {N : Type*} {L : Type*} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [AddCommGroup N]
    [Module R A] [Module R B] [Module R D] [Module R N] [CommRing L] [Algebra R L]
    (φ : SymmetricAlgebra R N →ₐ[R] L) (hφ : Function.Surjective φ)
    (e : A × D →ₗ[R] B × N) (he : Function.Surjective e) :
    ∃ F : SymmetricAlgebra R (A × D) →ₐ[R]
        (SymmetricAlgebra R B ⊗[R] L),
      Function.Surjective F ∧ ∀ x,
        F (SymmetricAlgebra.ι _ _ x) =
          SymmetricAlgebra.ι _ B (e x).1 ⊗ₜ[R] (1 : L) +
          (1 : SymmetricAlgebra R B) ⊗ₜ[R] φ (SymmetricAlgebra.ι R N (e x).2) := by
  let a := SymmetricAlgebra.map R e
  let b := SymmetricAlgebra.prodEquiv R B N
  let c := Algebra.TensorProduct.map (AlgHom.id R (SymmetricAlgebra R B))
    φ
  refine ⟨c.comp (b.toAlgHom.comp a), ?_, ?_⟩
  · have hc : Function.Surjective c := Algebra.TensorProduct.map_surjective (R := R) (S := R)
      (AlgHom.id R (SymmetricAlgebra R B)) φ
      (fun x => ⟨x, rfl⟩) hφ
    have ha : Function.Surjective a := SymmetricAlgebra.map_surjective R e he
    intro y
    obtain ⟨z, rfl⟩ := hc y
    obtain ⟨w, rfl⟩ := b.surjective z
    obtain ⟨x, rfl⟩ := ha w
    exact ⟨x, rfl⟩
  · intro x
    simp [a, b, c, SymmetricAlgebra.map_apply_ι, SymmetricAlgebra.prodEquiv_ι,
      Algebra.TensorProduct.map_tmul]

variable {P : Type*} [CommRing P] (I : Ideal P)
  {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  [Module (P ⧸ I) A] [Module (P ⧸ I) B] [Module (P ⧸ I) D]

/-- The stabilized cone times the free translation directions has a closed
embedding specified on linear coordinates by the stabilized comparison. -/
theorem exists_stabilizedConeAlgebra
    (e : A × D →ₗ[P ⧸ I] B × I.Cotangent) (he : Function.Surjective e) :
    ∃ F : SymmetricAlgebra (P ⧸ I) (A × D) →ₐ[P ⧸ I]
        (SymmetricAlgebra (P ⧸ I) B ⊗[P ⧸ I] I.AssociatedGraded),
      Function.Surjective F ∧ ∀ x,
        F (SymmetricAlgebra.ι _ _ x) =
          SymmetricAlgebra.ι _ B (e x).1 ⊗ₜ[P ⧸ I] (1 : I.AssociatedGraded) +
          (1 : SymmetricAlgebra (P ⧸ I) B) ⊗ₜ[P ⧸ I] Ideal.AssociatedGraded.ofCotangent I (e x).2 := by
  obtain ⟨F, hF, h⟩ := exists_stabilizedSymmetricQuotient
    (R := P ⧸ I) (A := A) (B := B) (D := D) (N := I.Cotangent) (L := I.AssociatedGraded)
    (Ideal.AssociatedGraded.symmetricAlgebraHom I)
    (Ideal.AssociatedGraded.symmetricAlgebraHom_surjective (I := I)) e he
  refine ⟨F, hF, fun x => ?_⟩
  rw [h, Ideal.AssociatedGraded.symmetricAlgebraHom_ι]

/-- On every test algebra, prescribing the extra coordinate leaves precisely
the translated normal-cone condition on the obstruction coordinate. -/
theorem stabilizedConePoint_iff
    {M : Type*} [CommRing M] [Algebra (P ⧸ I) M]
    (f : A →ₗ[P ⧸ I] B × I.Cotangent)
    (g : B × I.Cotangent →ₗ[P ⧸ I] D)
    (σ : D →ₗ[P ⧸ I] B × I.Cotangent)
    (hz : ∀ a, g (f a) = 0) (hs : g.comp σ = LinearMap.id)
    (hep : Function.Surjective (f.coprod σ))
    (stable : ∀ (ν : I.AssociatedGraded →ₐ[P ⧸ I] M) (t : D →ₗ[P ⧸ I] M),
      ∃ ν' : I.AssociatedGraded →ₐ[P ⧸ I] M, ∀ y : I.Cotangent,
        ν' (Ideal.AssociatedGraded.ofCotangent I y) =
          ν (Ideal.AssociatedGraded.ofCotangent I y) + t (g (0, y)))
    (m : A →ₗ[P ⧸ I] M) (q : D →ₗ[P ⧸ I] M) :
    (∃ (ν : I.AssociatedGraded →ₐ[P ⧸ I] M) (b : B →ₗ[P ⧸ I] M),
      ∀ a, b (f a).1 + ν (Ideal.AssociatedGraded.ofCotangent I (f a).2) = m a) ↔
    ∃! l : B × I.Cotangent →ₗ[P ⧸ I] M,
      (∃ ν : I.AssociatedGraded →ₐ[P ⧸ I] M, ∀ y : I.Cotangent,
        l (0, y) = ν (Ideal.AssociatedGraded.ofCotangent I y)) ∧ l.comp f = m ∧ l.comp σ = q := by
  let C : Set (B × I.Cotangent →ₗ[P ⧸ I] M) :=
    {l | ∃ ν : I.AssociatedGraded →ₐ[P ⧸ I] M, ∀ y : I.Cotangent,
      l (0, y) = ν (Ideal.AssociatedGraded.ofCotangent I y)}
  have hC : ∀ l ∈ C, ∀ t : D →ₗ[P ⧸ I] M, l + t.comp g ∈ C := by
    rintro l ⟨ν, hν⟩ t
    obtain ⟨ν', hν'⟩ := stable ν t
    exact ⟨ν', fun y => (congrArg (· + t (g (0, y))) (hν y)).trans (hν' y).symm⟩
  refine Iff.trans ?_ (stabilizedConormalPoint_iff f g σ hz hs hep C hC m q)
  constructor
  · rintro ⟨ν, b, h⟩
    refine ⟨b.coprod (ν.toLinearMap.comp (Ideal.AssociatedGraded.ofCotangent I)),
      ⟨ν, ?_⟩, LinearMap.ext h⟩
    intro y
    simp
  · rintro ⟨l, ⟨ν, hν⟩, rfl⟩
    refine ⟨ν, l.comp (LinearMap.inl _ _ _), fun a => ?_⟩
    rw [← hν]
    change l ((f a).1, 0) + l (0, (f a).2) = l (f a)
    rw [← map_add]
    simp

end HodgeAtoms
