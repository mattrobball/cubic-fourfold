module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtaleObject

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- In a functor satisfying affine étale descent, the glued element also
restricts to every additional test compatible with the original family. -/
theorem markedLift_glue_tests (F : CommRingCat.{u} ⥤ Type v)
    (glue : ∀ (R : CommRingCat.{u}) (ι : Type u) (A : ι → CommRingCat.{u}) (f : ∀ i, R ⟶ A i),
      (∀ i, Etale (Spec.map (f i))) →
      (∀ x : Spec R, ∃ i, ∃ y : Spec (A i), Spec.map (f i) y = x) →
      ∀ x : ∀ i, F.obj (A i), (∀ i j (B : CommRingCat.{u}) (p : A i ⟶ B) (q : A j ⟶ B),
        f i ≫ p = f j ≫ q → F.map p (x i) = F.map q (x j)) →
      ∃! t, ∀ i, F.map (f i) t = x i)
    (R : CommRingCat.{u}) (ι : Type u) (A : ι → CommRingCat.{u}) (f : ∀ i, R ⟶ A i)
    (he : ∀ i, Etale (Spec.map (f i)))
    (hs : ∀ x : Spec R, ∃ i, ∃ y : Spec (A i), Spec.map (f i) y = x)
    (x : ∀ i, F.obj (A i)) (hx : ∀ i j (B : CommRingCat.{u}) (p : A i ⟶ B) (q : A j ⟶ B),
        f i ≫ p = f j ≫ q → F.map p (x i) = F.map q (x j)) :
    ∃ t : F.obj R, (∀ i, F.map (f i) t = x i) ∧
      (∀ t', (∀ i, F.map (f i) t' = x i) → t' = t) ∧
      ∀ (T : CommRingCat.{u}) (a : R ⟶ T) (y : F.obj T),
        (∀ i (B : CommRingCat.{u}) (p : A i ⟶ B) (q : T ⟶ B),
          f i ≫ p = a ≫ q → F.map p (x i) = F.map q y) → F.map a t = y := by
  obtain ⟨t, ht, hu⟩ := glue R ι A f he hs x hx
  refine ⟨t, ht, hu, ?_⟩
  intro T a y hy
  let B := fun i => pushout (f i) a
  let p := fun i => pushout.inl (f i) a
  let q := fun i => pushout.inr (f i) a
  have sq (i : ι) : IsPullback (Spec.map (p i)) (Spec.map (q i)) (Spec.map (f i)) (Spec.map a) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (IsPushout.of_hasPushout _ _)
  have he' (i : ι) : Etale (Spec.map (q i)) :=
    MorphismProperty.of_isPullback (P := @Etale) (sq i) (he i)
  have hs' (z : Spec T) : ∃ i, ∃ v : Spec (B i), Spec.map (q i) v = z := by
    obtain ⟨i, b, hb⟩ := hs (Spec.map a z)
    obtain ⟨v, _, hv⟩ := Stacks.AlgebraicGeometry.IsPullback.exists_preimage_scheme (sq i) b z hb
    exact ⟨i, v, hv⟩
  have eq (i : ι) : F.map (q i) (F.map a t) = F.map (q i) y := by
    have w : f i ≫ p i = a ≫ q i := pushout.condition
    rw [← hy i (B i) (p i) (q i) w, ← ht, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, w]
  have hz := glue T ι B q he' hs' (fun i => F.map (q i) y) (by
    intro i j C l m h
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, h])
  exact hz.unique eq (fun _ => rfl)

end HodgeAtoms.Stack
