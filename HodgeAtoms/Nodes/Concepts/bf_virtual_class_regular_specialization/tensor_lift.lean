module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.centre_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.Ring.Constructions

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- The square of affine spectra obtained by tensoring an algebra map on the left
is Cartesian. -/
theorem regularSpecialization_tensorPullback {R S B : Type} [CommRing R] [CommRing S]
    [CommRing B] [Algebra R S] [Algebra R B] (A : Type) [CommRing A] [Algebra R A]
    (F : S →ₐ[R] B) :
    let V := Spec (.of (A ⊗[R] S))
    let b : V ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    let ι : Spec (.of (A ⊗[R] B)) ⟶ V :=
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R A) F).toRingHom)
    let q : Spec (.of B) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom F.toRingHom)
    let b' : Spec (.of (A ⊗[R] B)) ⟶ Spec (.of B) :=
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    IsPullback ι b' b q := by
  intro V b ι q b'
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R A S)
  refine IsPullback.of_right ?_ ?_ h
  · dsimp only [ι, q]
    rw [← Spec.map_comp, ← Spec.map_comp]
    have left : CommRingCat.ofHom (S := A ⊗[R] S)
          Algebra.TensorProduct.includeLeftRingHom ≫
        CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R A) F).toRingHom =
        CommRingCat.ofHom (S := A ⊗[R] B)
          Algebra.TensorProduct.includeLeftRingHom := by
      ext x
      change Algebra.TensorProduct.map (AlgHom.id R A) F (x ⊗ₜ[R] 1) = x ⊗ₜ[R] 1
      simp
    have base : CommRingCat.ofHom (algebraMap R S) ≫ CommRingCat.ofHom F.toRingHom =
        CommRingCat.ofHom (algebraMap R B) := by
      ext x
      exact F.commutes x
    rw [left, base]
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct R A B)
  · dsimp only [ι, b, b', q]
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    change Algebra.TensorProduct.map (AlgHom.id R A) F (1 ⊗ₜ[R] x) = 1 ⊗ₜ[R] F x
    simp

set_option backward.isDefEq.respectTransparency false in
/-- If a closed substack cuts out the specified graded quotient on a chart, its
inverse image after tensoring is cut out by the base-changed quotient. -/
theorem regularSpecialization_tensorLift {Z : StackInGroupoids.{0}}
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (I J : Ideal R)
    (CE : ClosedSubstack Z) (t' : StackInGroupoids.Hom (schemeStack (Spec (.of S))) Z) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
    ∀ (F : S →ₐ[R] J.AssociatedGraded) (_ : Function.Surjective F)
      (_ : ∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of S)),
        CE.objects.prop ⟨op Y⟩ ((t'.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of J.AssociatedGraded), z ≫ Spec.map (CommRingCat.ofHom F.toRingHom) = y),
      let V := Spec (.of (I.AssociatedGraded ⊗[R] S))
      let b : V ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
      let ι : Spec (.of (I.AssociatedGraded ⊗[R] J.AssociatedGraded)) ⟶ V :=
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F).toRingHom)
      AlgebraicGeometry.IsClosedImmersion ι ∧
        ∀ (Y : Scheme.{0}) (s : Y ⟶ V),
          CE.objects.prop ⟨op Y⟩ ((((schemeStackMap b).vcomp t').app ⟨op Y⟩).toFunctor.obj ⟨⟨s⟩⟩) ↔
            ∃ l : Y ⟶ Spec (.of (I.AssociatedGraded ⊗[R] J.AssociatedGraded)), l ≫ ι = s := by
  intro F hF cut V b ι
  let q : Spec (.of J.AssociatedGraded) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom F.toRingHom)
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  let : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
  let : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
  let b' : Spec (.of (I.AssociatedGraded ⊗[R] J.AssociatedGraded)) ⟶ Spec (.of J.AssociatedGraded) :=
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
  have pb : IsPullback ι b' b q := regularSpecialization_tensorPullback I.AssociatedGraded F
  constructor
  · have : AlgebraicGeometry.IsClosedImmersion q :=
      AlgebraicGeometry.IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (R := S) (S := J.AssociatedGraded) F.toRingHom) hF
    rw [← pb.isoPullback_hom_fst]
    infer_instance
  intro Y s
  refine (cut Y (s ≫ b)).trans ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    exact ⟨pb.lift s z hz.symm, pb.lift_fst _ _ _⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l ≫ b', by rw [Category.assoc, ← pb.w, Category.assoc]⟩

end HodgeAtoms.Stack
