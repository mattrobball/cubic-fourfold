module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stabilized_algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_normal_cone_tangent_translation
public import TauCeti.RingTheory.Derivation.Basic
import Mathlib.Algebra.Algebra.Tower

public section

set_option autoImplicit false

namespace HodgeAtoms

variable {P : Type*} [CommRing P] (I : Ideal P)
  {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  [Module (P ⧸ I) A] [Module (P ⧸ I) B] [Module (P ⧸ I) D]

/-- Translation invariance for the affine point criterion follows from smoothness
when the conormal part of the difference map is induced by a derivation. -/
theorem stabilizedConePoint_iff_of_smooth
    {R : Type*} [CommRing R] [Algebra R P] [Algebra.Smooth R P]
    [Module P D] [Module R D] [IsScalarTower R P D] [IsScalarTower P (P ⧸ I) D]
    {M : Type*} [CommRing M] [Algebra (P ⧸ I) M]
    [Algebra R M] [Algebra P M] [IsScalarTower R P M] [IsScalarTower P (P ⧸ I) M]
    (f : A →ₗ[P ⧸ I] B × I.Cotangent)
    (g : B × I.Cotangent →ₗ[P ⧸ I] D)
    (σ : D →ₗ[P ⧸ I] B × I.Cotangent)
    (hz : ∀ a, g (f a) = 0) (hs : g.comp σ = LinearMap.id)
    (hep : Function.Surjective (f.coprod σ))
    (d : Derivation R P D) (hd : ∀ x : I, g (0, I.toCotangent x) = d x.val)
    (m : A →ₗ[P ⧸ I] M) (q : D →ₗ[P ⧸ I] M) :
    (∃ (ν : I.AssociatedGraded →ₐ[P ⧸ I] M) (b : B →ₗ[P ⧸ I] M),
      ∀ a, b (f a).1 + ν (Ideal.AssociatedGraded.ofCotangent I (f a).2) = m a) ↔
    ∃! l : B × I.Cotangent →ₗ[P ⧸ I] M,
      (∃ ν : I.AssociatedGraded →ₐ[P ⧸ I] M, ∀ y : I.Cotangent,
        l (0, y) = ν (Ideal.AssociatedGraded.ofCotangent I y)) ∧ l.comp f = m ∧ l.comp σ = q := by
  refine stabilizedConePoint_iff I f g σ hz hs hep ?_ m q
  intro ν t
  obtain ⟨c, hc, _⟩ := affineNormalConeTangentTranslation I (ν.restrictScalars P)
    ((t.restrictScalars P).compDer d)
  refine ⟨AlgHom.extendScalarsOfSurjective (R := P) (S := P ⧸ I)
    Ideal.Quotient.mk_surjective c, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective y
  rw [Ideal.AssociatedGraded.ofCotangent_toCotangent, hd]
  exact hc ⟨x, by rw [pow_one]; exact x.property⟩

end HodgeAtoms
