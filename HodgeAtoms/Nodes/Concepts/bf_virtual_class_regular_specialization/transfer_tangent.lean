module

public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- Two prescribed field points each lift along a surjective map after one
common extension of their field of definition. -/
theorem regularSpecialization_commonLifts {F : Type} [Field F] {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (q : X' ⟶ Y') [Surjective p] [Surjective q]
    (i : Spec (.of F) ⟶ Y) (j : Spec (.of F) ⟶ Y') :
    ∃ (L : Type) (_ : Field L) (g : Spec (.of L) ⟶ Spec (.of F))
      (a : Spec (.of L) ⟶ X) (b : Spec (.of L) ⟶ X'),
      a ≫ p = g ≫ i ∧ b ≫ q = g ≫ j := by
  let u := pullback.snd p i
  let v := pullback.snd q (u ≫ j)
  have : Surjective u := inferInstanceAs (Surjective (pullback.snd p i))
  have : Surjective v := inferInstanceAs (Surjective (pullback.snd q (u ≫ j)))
  obtain ⟨x, _⟩ := u.surjective (Classical.arbitrary (Spec (.of F)))
  obtain ⟨y, _⟩ := v.surjective x
  let r := (pullback q (u ≫ j)).fromSpecResidueField y
  refine ⟨(pullback q (u ≫ j)).residueField y, inferInstance, r ≫ v ≫ u,
    r ≫ v ≫ pullback.fst p i, r ≫ pullback.fst q (u ≫ j), ?_, ?_⟩
  · simp only [Category.assoc, pullback.condition, u]
  · simp only [Category.assoc, pullback.condition, v]

/-- Equality of two residue units after lifting prescribed field points to a
common extension implies equality of the descended units at the original points. -/
theorem regularSpecialization_transferTangent {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (q : X' ⟶ Y') (z : X) (z' : X')
    (s : (X.residueField z)ˣ) (s' : (X'.residueField z')ˣ)
    (v : (Y.residueField (p z))ˣ) (v' : (Y'.residueField (q z'))ˣ)
    (hv : Units.map (p.residueFieldMap z).hom.toMonoidHom v = s)
    (hv' : Units.map (q.residueFieldMap z').hom.toMonoidHom v' = s')
    {F : Type} [Field F] (i : Spec (.of F) ⟶ Spec (Y.residueField (p z)))
    (j : Spec (.of F) ⟶ Spec (Y'.residueField (q z')))
    (h : ∀ (L : Type) [Field L] (g : Spec (.of L) ⟶ Spec (.of F))
      (a : Spec (.of L) ⟶ Spec (X.residueField z)) (b : Spec (.of L) ⟶ Spec (X'.residueField z')),
      a ≫ Spec.map (p.residueFieldMap z) = g ≫ i →
      b ≫ Spec.map (q.residueFieldMap z') = g ≫ j →
      a.appTop ((Scheme.ΓSpecIso _).inv s.val) = b.appTop ((Scheme.ΓSpecIso _).inv s'.val)) :
    i.appTop ((Scheme.ΓSpecIso _).inv v.val) = j.appTop ((Scheme.ΓSpecIso _).inv v'.val) := by
  have : Surjective (Spec.map (p.residueFieldMap z)) :=
    Stacks.AlgebraicGeometry.surjective_specMap_of_field (p.residueFieldMap z).hom
  have : Surjective (Spec.map (q.residueFieldMap z')) :=
    Stacks.AlgebraicGeometry.surjective_specMap_of_field (q.residueFieldMap z').hom
  obtain ⟨L,hL,g,a,b,ha,hb⟩ := regularSpecialization_commonLifts
    (Spec.map (p.residueFieldMap z)) (Spec.map (q.residueFieldMap z')) i j
  have hEq := h L g a b ha hb
  subst s s'
  have h₁ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (p.residueFieldMap z)) v.val
  have h₂ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (q.residueFieldMap z')) v'.val
  have hinj : Function.Injective g.appTop := by
    have he : Function.Injective (g.appTop.hom.comp (Scheme.ΓSpecIso (.of F)).inv.hom) :=
      RingHom.injective _
    exact Function.Injective.of_comp_right he
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of F)).inv).2
  apply hinj
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h₁ h₂
  change a.appTop ((Scheme.ΓSpecIso _).inv ((p.residueFieldMap z) v.val)) =
    b.appTop ((Scheme.ΓSpecIso _).inv ((q.residueFieldMap z') v'.val)) at hEq
  rw [h₁, h₂, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply _ b.appTop,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ha, hb,
    Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hEq
  exact hEq

end HodgeAtoms
