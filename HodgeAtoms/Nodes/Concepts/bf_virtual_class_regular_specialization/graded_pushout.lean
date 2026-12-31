module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_graded_point
public import Mathlib.AlgebraicGeometry.Pullbacks
import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_surjective
import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_algebra

public section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- The canonical graded map realizes the pushout along any flat
change of the ambient ring, also with a specified ideal upstairs. -/
theorem regularSpecialization_gradedPushout {R A : Type} [CommRing R] [CommRing A]
    (I : Ideal R) (J : Ideal A) (f : R →+* A) (hf : f.Flat)
    (he : J = I.map f) (h : I ≤ J.comap f) :
    IsPushout (CommRingCat.ofHom (algebraMap R I.AssociatedGraded) : CommRingCat.of R ⟶ CommRingCat.of I.AssociatedGraded) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h))
      (CommRingCat.ofHom (algebraMap A J.AssociatedGraded) : CommRingCat.of A ⟶ CommRingCat.of J.AssociatedGraded) := by
  subst J
  let _ := f.toAlgebra
  refine IsPushout.mk' ?_ ?_ ?_
  · exact CommRingCat.hom_ext (RingHom.ext (Ideal.AssociatedGraded.map_algebraMap f h))
  · intro M a b ha hb
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨y, rfl⟩ := normalConeBaseChangeSurjective A I z
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r x =>
      have eq : normalConeBaseChangeAlgebra A I (r ⊗ₜ[R] x) =
          r • Ideal.AssociatedGraded.map f h x := by rfl
      rw [eq, Algebra.smul_def, map_mul, map_mul]
      exact congrArg₂ (· * ·) (ConcreteCategory.congr_hom hb r) (ConcreteCategory.congr_hom ha x)
  · intro M a b eq
    let _ := b.hom.toAlgebra
    obtain ⟨c, hc⟩ := regularSpecialization_flatGradedPoint I (I.map f) f hf rfl h a.hom
      (fun r => ConcreteCategory.congr_hom eq r)
    exact ⟨CommRingCat.ofHom c.toRingHom, CommRingCat.hom_ext (RingHom.ext hc),
      CommRingCat.hom_ext (RingHom.ext c.commutes)⟩

end HodgeAtoms.Stack
