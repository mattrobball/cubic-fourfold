module

public import Mathlib.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.natural_ring_auto_eq_id

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A natural ring automorphism of the global sections functor over a scheme
fixes each section. On affines this follows by testing all algebras over the
coordinate ring, and the affine cover detects equality. -/
theorem globalSections_over_aut_apply {S : Scheme.{u}}
    (g : ∀ X : Over S, Γ(X.left, ⊤) ≅ Γ(X.left, ⊤))
    (hn : ∀ {X Y : Over S} (f : X ⟶ Y),
      (g Y).hom ≫ f.left.appTop = f.left.appTop ≫ (g X).hom)
    (X : Over S) (x : Γ(X.left, ⊤)) : (g X).hom x = x := by
  have hSpec : ∀ (A : CommRingCat.{u}) (h : Spec A ⟶ S),
      (g (Over.mk h)).hom = 𝟙 _ := by
    intro A h
    let eOf : ∀ {B : CommRingCat.{u}} (i : A ⟶ B), B ≅ B := fun {B} i =>
      (Scheme.ΓSpecIso B).symm ≪≫ g (Over.mk (Spec.map i ≫ h)) ≪≫ Scheme.ΓSpecIso B
    let b : ∀ {B : Type u} [CommRing B], (A →+* B) → (B ≃+* B) := fun {B} _ i =>
      (eOf (B := CommRingCat.of B) (CommRingCat.ofHom i)).commRingCatIsoToRingEquiv
    have hb_nat : ∀ {B C : Type u} [CommRing B] [CommRing C]
        (i : A →+* B) (j : A →+* C) (f : B →+* C),
        f.comp i = j → ∀ x : B, f (b i x) = b j (f x) := by
      intro B C _ _ i j f hcomp x
      let B' : CommRingCat.{u} := CommRingCat.of B
      let C' : CommRingCat.{u} := CommRingCat.of C
      let i' : A ⟶ B' := CommRingCat.ofHom i
      let j' : A ⟶ C' := CommRingCat.ofHom j
      let f' : B' ⟶ C' := CommRingCat.ofHom f
      have hif : i' ≫ f' = j' := by
        apply ConcreteCategory.ext
        apply RingHom.ext
        intro a
        exact congrArg (fun φ => φ a) hcomp
      have hspec_comp : Spec.map f' ≫ (Spec.map i' ≫ h) = Spec.map j' ≫ h := by
        rw [← Category.assoc, ← Spec.map_comp, hif]
      have happ : (g (Over.mk (Spec.map i' ≫ h))).hom ≫ (Spec.map f').appTop =
          (Spec.map f').appTop ≫ (g (Over.mk (Spec.map j' ≫ h))).hom :=
        hn (Over.homMk (Spec.map f') hspec_comp :
          Over.mk (Spec.map j' ≫ h) ⟶ Over.mk (Spec.map i' ≫ h))
      have hring : (eOf i').hom ≫ f' = f' ≫ (eOf j').hom := by
        simp only [eOf, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        have h2 := congrArg
          (fun k => (Scheme.ΓSpecIso B').inv ≫ k ≫ (Scheme.ΓSpecIso C').hom) happ
        simp only [AlgebraicGeometry.Spec.map_appTop, Category.assoc,
          Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h2
        exact h2
      have hx := congrArg (fun φ : B' ⟶ C' => φ x) hring
      have hbi : b i x = (eOf i').hom.hom x :=
        congrArg (fun φ : B →+* B => φ x) (eOf i').commRingCatIsoToRingEquiv_toRingHom
      have hbj : b j (f x) = (eOf j').hom.hom (f x) :=
        congrArg (fun φ : C →+* C => φ (f x)) (eOf j').commRingCatIsoToRingEquiv_toRingHom
      rw [hbi, hbj]
      exact hx
    have hid := natural_ring_auto_eq_id b hb_nat (RingHom.id A)
    have heid : (eOf (𝟙 A)).hom = 𝟙 A := by
      apply ConcreteCategory.ext
      apply RingHom.ext
      intro x
      have hx : b (RingHom.id A) x = x := congrArg (fun e : A ≃+* A => e x) hid
      have hbi : b (RingHom.id A) x = (eOf (𝟙 A)).hom.hom x :=
        congrArg (fun φ : A →+* A => φ x)
          (eOf (B := A) (𝟙 A)).commRingCatIsoToRingEquiv_toRingHom
      exact hbi.symm.trans hx
    have hspec_id : Spec.map (𝟙 A) ≫ h = h := by
      rw [Spec.map_id, Category.id_comp]
    change (Scheme.ΓSpecIso A).inv ≫ (g (Over.mk (Spec.map (𝟙 A) ≫ h))).hom ≫ (Scheme.ΓSpecIso A).hom = 𝟙 A at heid
    have he : (Scheme.ΓSpecIso A).inv ≫ (g (Over.mk h)).hom ≫ (Scheme.ΓSpecIso A).hom = 𝟙 A := by
      rw [hspec_id] at heid
      exact heid
    have hh := congrArg (fun k : A ⟶ A => (Scheme.ΓSpecIso A).hom ≫ k ≫ (Scheme.ΓSpecIso A).inv) he
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp] at hh
    exact hh
  apply Scheme.OpenCover.ext_elem _ _ X.left.affineCover
  intro i
  let f := X.left.affineCover.f i
  have he : (g (Over.mk (f ≫ X.hom))).hom = 𝟙 _ := hSpec _ (f ≫ X.hom)
  have he' := hn (Over.homMk f rfl : Over.mk (f ≫ X.hom) ⟶ X)
  rw [he] at he'
  exact congrArg (fun k : Γ(X.left, ⊤) ⟶ _ => k x) he'

end HodgeAtoms.Stack
