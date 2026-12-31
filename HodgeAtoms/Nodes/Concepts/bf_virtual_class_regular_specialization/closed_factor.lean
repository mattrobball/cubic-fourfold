module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.quotient_chart
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.punctured_test

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- For a closed substack on an affine chart it suffices to check its
proposed affine representative on affine test schemes. -/
theorem regularSpecialization_closedFactor {B : Scheme.{0}} {X : StackOver B}
    (L : ClosedSubstack X.X) {R : Type} [CommRing R]
    (u : StackInGroupoids.Hom (schemeStack (Spec (.of R))) X.X)
    {A : Scheme.{0}} [IsAffine A] (f : A ⟶ Spec (.of R))
    (test : ∀ (S : Scheme.{0}) [IsAffine S] (s : S ⟶ Spec (.of R)),
      L.objects.prop ⟨op S⟩ ((u.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩) ↔
        ∃ w : S ⟶ A, w ≫ f = s) :
    ∀ (S : Scheme.{0}) (s : S ⟶ Spec (.of R)),
      L.objects.prop ⟨op S⟩ ((u.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩) ↔
        ∃ w : S ⟶ A, w ≫ f = s := by
  obtain ⟨I, a, sq⟩ := regularSpecialization_quotientChart (X := X) L u
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have mem := fun {T : Scheme.{0}} (t : T ⟶ Spec (.of R)) =>
    regularSpecialization_chartMember (X := X) L sq t
  obtain ⟨b, hb⟩ := (test _ i).mp ((mem i).mp ⟨𝟙 _, Category.id_comp _⟩)
  obtain ⟨c, hc⟩ := (mem f).mpr ((test _ f).mpr ⟨𝟙 _, Category.id_comp _⟩)
  intro S s
  rw [← mem s]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w ≫ b, (Category.assoc _ _ _).trans (congrArg (w ≫ ·) hb)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w ≫ c, (Category.assoc _ _ _).trans (congrArg (w ≫ ·) hc)⟩

end HodgeAtoms.Stack
