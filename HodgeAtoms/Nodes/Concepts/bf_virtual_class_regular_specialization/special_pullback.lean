module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.special_ideal
public import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.RingTheory.ColimitPresentation.FinitePresentation

public section
open CategoryTheory AlgebraicGeometry HodgeAtoms.extendedReesAlgebra
namespace HodgeAtoms.Stack

/-- Two affine closed immersions form a Cartesian square over a
given map when their kernels are related by extension. -/
theorem regularSpecialization_quotientPullback {B C D E : Type}
    [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    (a : B →+* C) (v : B →+* D) (π : D →+* E) (ha : Function.Surjective a)
    (surj : Function.Surjective π) (ker : (RingHom.ker a).map v = RingHom.ker π) :
    ∃ b : Spec (.of E) ⟶ Spec (.of C), IsPullback b (Spec.map (CommRingCat.ofHom π))
      (Spec.map (CommRingCat.ofHom a)) (Spec.map (CommRingCat.ofHom v)) := by
  have le : RingHom.ker a ≤ RingHom.ker (π.comp v) := by
    intro x hx
    exact ker.le (Ideal.mem_map_of_mem _ hx)
  let b := a.liftOfSurjective ha ⟨π.comp v, le⟩
  have eq : b.comp a = π.comp v := a.liftOfSurjective_comp ha ⟨_, le⟩
  let u : CommRingCat.of C ⟶ CommRingCat.of E := CommRingCat.ofHom b
  let w : CommRingCat.of B ⟶ CommRingCat.of D := CommRingCat.ofHom v
  let r : CommRingCat.of D ⟶ CommRingCat.of E := CommRingCat.ofHom π
  exact ⟨Spec.map u, isPullback_SpecMap_of_isPushout (CommRingCat.ofHom a) w u r
    (Stacks.ColimitPresentation.FiniteStage.isPushout_of_surjective _ _ _ _
      (CommRingCat.hom_ext eq) ha surj ker.symm)⟩

/-- The special fibre of a parameter-regular closed subscheme restricting
to a given quotient off zero is Cartesian with the normal cone of the
restricted ideal via its canonical graded map. -/
theorem regularSpecialization_specialPullback {R A C : Type} [CommRing R] [CommRing A] [CommRing C]
    (J : Ideal R) (K : Ideal A) (f : R →+* A) (hf : Function.Surjective f)
    (e : J.map f = K) (h : J ≤ K.comap f) :
    let B := extendedReesAlgebra J
    let t := param J
    let Q := (RingHom.ker f).map (algebraMap R B)
    ∀ (a : B →+* C) (_ : Function.Surjective a) (S : Type) [CommRing S] [Algebra B S]
      [IsLocalization.Away t S], IsSMulRegular C (a t) →
      (RingHom.ker a).map (algebraMap B S) = Q.map (algebraMap B S) →
      ∃ b : Spec (.of K.AssociatedGraded) ⟶ Spec (.of C),
        IsPullback b (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h)))
          (Spec.map (CommRingCat.ofHom a)) (Spec.map (CommRingCat.ofHom (symbol J).toRingHom : CommRingCat.of B ⟶ CommRingCat.of J.AssociatedGraded)) := by
  intro B t Q a ha S _ _ _ reg loc
  have sat (x : B) (hx : t * x ∈ RingHom.ker a) : x ∈ RingHom.ker a := by
    rw [RingHom.mem_ker, map_mul] at hx
    rw [RingHom.mem_ker]
    apply reg
    simpa only [smul_eq_mul, mul_zero] using hx
  obtain ⟨_, ker⟩ := regularSpecialization_specialIdeal J K f hf e h (RingHom.ker a) S sat loc
  let v := (symbol J).toRingHom
  let π := Ideal.AssociatedGraded.map f h
  have surj : Function.Surjective π := by
    obtain ⟨hp, _, sym⟩ := regularSpecialization_reesQuotient J K f hf e
    intro y
    obtain ⟨z, rfl⟩ := symbol_surjective K y
    obtain ⟨x, rfl⟩ := hp z
    exact ⟨symbol J x, (sym h x).symm⟩
  exact @regularSpecialization_quotientPullback B C J.AssociatedGraded K.AssociatedGraded
    _ _ _ _ a v π ha surj ker

end HodgeAtoms.Stack
