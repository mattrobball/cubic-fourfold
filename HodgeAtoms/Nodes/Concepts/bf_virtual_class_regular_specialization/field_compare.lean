module

public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

public section
open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Residue values agreeing at a common lift after a field extension
agree when evaluated on the original field points. -/
theorem regularSpecialization_fieldCompare {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : X ⟶ Z) {L L' : Type} [Field L] [Field L']
    (y : Y) (z : Z) (s : Y.residueField y) (t : Z.residueField z)
    (a : Spec (.of L) ⟶ Spec (Y.residueField y))
    (b : Spec (.of L) ⟶ Spec (Z.residueField z))
    (r : Spec (.of L') ⟶ Spec (.of L)) (c : Spec (.of L') ⟶ X)
    (hf : c ≫ f = r ≫ a ≫ Y.fromSpecResidueField y)
    (hg : c ≫ g = r ≫ b ≫ Z.fromSpecResidueField z)
    (agree : ∀ (x : X) (e : f x = y) (d : g x = z),
      f.residueFieldMap x ((Y.residueFieldCongr e).inv s) =
        g.residueFieldMap x ((Z.residueFieldCongr d).inv t)) :
    a.appTop ((Scheme.ΓSpecIso _).inv s) = b.appTop ((Scheme.ΓSpecIso _).inv t) := by
  obtain ⟨⟨x, k⟩, hk⟩ := (Scheme.SpecToEquivOfField L' X).symm.surjective c
  change Spec.map k ≫ X.fromSpecResidueField x = c at hk
  have aux {W : Scheme.{0}} (p : X ⟶ W) (w : W)
      (i : Spec (.of L) ⟶ Spec (W.residueField w))
      (h : c ≫ p = r ≫ i ≫ W.fromSpecResidueField w) :
      ∃ e : p x = w, ∀ u : W.residueField w,
        r.appTop (i.appTop ((Scheme.ΓSpecIso _).inv u)) =
          (Scheme.ΓSpecIso _).inv (k (p.residueFieldMap x ((W.residueFieldCongr e).inv u))) := by
    obtain ⟨j,hj⟩ := Spec.map_surjective (r ≫ i)
    have eq : (⟨p x, p.residueFieldMap x ≫ k⟩ : Σ w : W, W.residueField w ⟶ .of L') =
        ⟨w, j⟩ := by
      apply (Scheme.SpecToEquivOfField L' W).symm.injective
      change Spec.map (p.residueFieldMap x ≫ k) ≫ W.fromSpecResidueField (p x) =
        Spec.map j ≫ W.fromSpecResidueField w
      rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
        ← Category.assoc, hk, h, hj, Category.assoc]
    obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp eq
    change p x = w at e
    change p.residueFieldMap x ≫ k = (W.residueFieldCongr e).hom ≫ j at he
    refine ⟨e, fun u => ?_⟩
    have h₁ : (W.residueFieldCongr e).inv ≫ p.residueFieldMap x ≫ k = j := by
      rw [he, Iso.inv_hom_id_assoc]
    have h₂ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality j) u
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h₂
    change _ = (Scheme.ΓSpecIso _).inv (((W.residueFieldCongr e).inv ≫ p.residueFieldMap x ≫ k) u)
    rw [h₁]
    have h₃ : (r ≫ i).appTop ((Scheme.ΓSpecIso _).inv u) = (Scheme.ΓSpecIso _).inv (j u) := by
      rw [← hj]
      exact h₂.symm
    rw [Scheme.Hom.comp_appTop] at h₃
    exact h₃
  obtain ⟨e, he⟩ := aux f y a hf
  obtain ⟨d, hd⟩ := aux g z b hg
  have hinj : Function.Injective r.appTop := by
    have hi : Function.Injective (r.appTop.hom.comp (Scheme.ΓSpecIso (.of L)).inv.hom) :=
      RingHom.injective _
    exact Function.Injective.of_comp_right hi
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).inv).2
  apply hinj
  rw [he, hd, agree x e d]

end HodgeAtoms.Stack
