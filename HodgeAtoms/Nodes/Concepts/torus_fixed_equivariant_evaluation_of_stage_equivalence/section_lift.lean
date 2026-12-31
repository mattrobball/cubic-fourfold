module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Lifting a map of pseudofunctors along a section on objects

Let `J : B ⥤ᵖ G` be a pseudofunctor bijective on objects. A transformation `α : L ⟶ Q` of
pseudofunctors on `G` whose restriction to `B` is isomorphic to `φ` can be replaced by one whose
restriction to `B` is `φ`.
-/

public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w₁ w₂

namespace HodgeAtoms

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {G : Type u₂} [Bicategory.{w₂, v₂} G]
  {C : Type u₃} [Bicategory.{v₄, v₃} C]

/-- Replace the components of a strong transformation by isomorphic arrows, conjugating the
naturality isomorphisms. -/
def strongTransReplace {P Q : B ⥤ᵖ C} (s : P ⟶ Q)
    (c : ∀ x, Σ b : P.obj x ⟶ Q.obj x, (s.app x ≅ b)) : P ⟶ Q where
  app x := (c x).1
  naturality f := Bicategory.whiskerLeftIso (P.map f) (c _).2.symm ≪≫ s.naturality f ≪≫
    Bicategory.whiskerRightIso (c _).2 (Q.map f)
  naturality_naturality η := by
    simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom,
      Iso.symm_hom, ← Category.assoc]
    rw [← Bicategory.whisker_exchange (P.map₂ η) ((c _).2.inv)]
    simp
    rw [Bicategory.whisker_exchange ((c _).2.hom) (Q.map₂ η)]
  naturality_id a := by
    simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom,
      Iso.symm_hom, Category.assoc]
    rw [← Bicategory.whisker_exchange ((c a).2.hom) ((Q.mapId a).hom)]
    simp
    simp only [← Category.assoc]
    rw [Bicategory.whisker_exchange ((P.mapId a).hom) ((c a).2.inv)]
    simp
  naturality_comp f g := by
    simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom,
      Iso.symm_hom, Category.assoc, ← Bicategory.whisker_exchange, Bicategory.whiskerRight_comp,
      Bicategory.whiskerLeft_comp]
    simp
    simp only [← Category.assoc]
    rw [Bicategory.whisker_exchange ((P.mapComp f g).hom) ((c _).2.inv)]
    simp [Bicategory.comp_whiskerLeft]

/-- Two strong transformations are equal when their components and their naturality isomorphisms
are. -/
theorem strongTrans_ext_heq {P Q : B ⥤ᵖ C} {s t : P ⟶ Q} (happ : ∀ a, s.app a = t.app a)
    (hnat : ∀ {a b : B} (f : a ⟶ b), HEq (s.naturality f) (t.naturality f)) : s = t := by
  obtain ⟨app₁, nat₁, _, _, _⟩ := s
  obtain ⟨app₂, nat₂, _, _, _⟩ := t
  obtain rfl : app₁ = app₂ := funext happ
  congr 1
  funext a b f
  exact eq_of_heq (hnat f)

/-- Equal strong transformations between equal pseudofunctors have equal components and
naturality isomorphisms. -/
theorem strongTrans_heq_components {P Q P' Q' : B ⥤ᵖ C} (hP : P = P') (hQ : Q = Q')
    {s : P ⟶ Q} {t : P' ⟶ Q'} (h : HEq s t) :
    (∀ a, HEq (s.app a) (t.app a)) ∧
      ∀ {a b : B} (f : a ⟶ b), HEq (s.naturality f) (t.naturality f) := by
  subst hP hQ
  obtain rfl := eq_of_heq h
  exact ⟨fun _ => HEq.rfl, fun _ => HEq.rfl⟩

/-- Strong transformations between equal pseudofunctors with equal components and naturality
isomorphisms are equal. -/
theorem strongTrans_heq_of_components {P Q P' Q' : B ⥤ᵖ C} (hP : P = P') (hQ : Q = Q')
    {s : P ⟶ Q} {t : P' ⟶ Q'} (happ : ∀ a, HEq (s.app a) (t.app a))
    (hnat : ∀ {a b : B} (f : a ⟶ b), HEq (s.naturality f) (t.naturality f)) : HEq s t := by
  subst hP hQ
  exact heq_of_eq (strongTrans_ext_heq (fun a => eq_of_heq (happ a)) hnat)

/-- The conjugate of the naturality isomorphism of `s` along an isomorphism `e : s ≅ t` is the
naturality isomorphism of `t`. -/
theorem strongTrans_naturality_conj {P Q : B ⥤ᵖ C} {s t : P ⟶ Q} (e : s ≅ t) {a b : B}
    (f : a ⟶ b) :
    Bicategory.whiskerLeftIso (P.map f) (Pseudofunctor.StrongTrans.isoApp e b).symm ≪≫
      s.naturality f ≪≫
        Bicategory.whiskerRightIso (Pseudofunctor.StrongTrans.isoApp e a) (Q.map f) =
      t.naturality f := by
  apply Iso.ext
  have h : P.map f ◁ e.hom.as.app b ≫ (t.naturality f).hom =
      (s.naturality f).hom ≫ e.hom.as.app a ▷ Q.map f := e.hom.as.naturality f
  have hb : e.inv.as.app b ≫ e.hom.as.app b = 𝟙 (t.app b) := by
    have := (Pseudofunctor.StrongTrans.isoApp e b).inv_hom_id
    rwa [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] at this
  have h₂ : P.map f ◁ e.inv.as.app b ≫ P.map f ◁ e.hom.as.app b = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, hb, Bicategory.whiskerLeft_id]
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
    Pseudofunctor.StrongTrans.isoApp_inv]
  rw [← h, ← Category.assoc, h₂, Category.id_comp]

/-- Two transports of an arrow along equalities of its ends do not change it. -/
theorem heq_of_eqRec_eqRec_eq {T : Type*} {Hom : T → T → Type*} {a a' b b' : T} (ha : a = a')
    (hb : b = b') {s : Hom a b} {t : Hom a' b'}
    (h : (ha ▸ (hb ▸ s : Hom a b') : Hom a' b') = t) : HEq s t := by
  subst ha hb h
  rfl

/-- A family over the objects of `G` with prescribed values at the objects `J b`. -/
theorem exists_family_of_section {B' G' : Type*} {T : G' → Type*} (J : B' → G') (r : G' → B')
    (hr : ∀ x, J (r x) = x) (hJ : ∀ b, r (J b) = b) (F : ∀ b, T (J b)) :
    ∃ c : ∀ x, T x, ∀ b, c (J b) = F b := by
  have key : ∀ {b b' : B'} (h : b = b') (h' : J b = J b'), h' ▸ F b = F b' := by
    rintro b _ rfl _
    rfl
  exact ⟨fun x => hr x ▸ F (r x), fun b => key (hJ b) (hr (J b))⟩

/-- A transformation whose restriction along `J` is isomorphic to `φ` can be replaced by one whose
restriction is `φ`, when `J` is bijective on objects. -/
theorem exists_strongTrans_whiskerLeft_eq (J : B ⥤ᵖ G) (r : G → B) (hr : ∀ x, J.obj (r x) = x)
    (hJ : ∀ b, r (J.obj b) = b) {P Q : G ⥤ᵖ C} (s : P ⟶ Q) {φ : J.comp P ⟶ J.comp Q}
    (e : J.whiskerLeft s ≅ φ) : ∃ α : P ⟶ Q, J.whiskerLeft α = φ := by
  obtain ⟨c, hc⟩ := exists_family_of_section (T := fun x => Σ b : P.obj x ⟶ Q.obj x, (s.app x ≅ b))
    J.obj r hr hJ (fun b => ⟨φ.app b, Pseudofunctor.StrongTrans.isoApp e b⟩)
  refine ⟨strongTransReplace s c, strongTrans_ext_heq (fun b => congrArg Sigma.fst (hc b))
    fun {a b} f => ?_⟩
  have key : ∀ (x : Σ b : P.obj (J.obj a) ⟶ Q.obj (J.obj a), (s.app (J.obj a) ≅ b))
      (y : Σ b' : P.obj (J.obj b) ⟶ Q.obj (J.obj b), (s.app (J.obj b) ≅ b')),
      x = ⟨φ.app a, Pseudofunctor.StrongTrans.isoApp e a⟩ →
      y = ⟨φ.app b, Pseudofunctor.StrongTrans.isoApp e b⟩ →
      HEq (Bicategory.whiskerLeftIso (P.map (J.map f)) y.2.symm ≪≫ s.naturality (J.map f) ≪≫
        Bicategory.whiskerRightIso x.2 (Q.map (J.map f))) (φ.naturality f) := by
    rintro _ _ rfl rfl
    exact heq_of_eq (strongTrans_naturality_conj e f)
  exact key _ _ (hc a) (hc b)

/-- Let `J` be bijective on objects, `k : L ⟶ Y` a one-sided inverse of `ℓ : Y ⟶ L`, and `ψ`
isomorphic to `ℓ ≫ φ`. If `k` and `ψ` are restrictions along `J`, then so is `φ`, for the same
pseudofunctors. -/
theorem exists_strongTrans_whiskerLeft_heq (J : B ⥤ᵖ G) (r : G → B) (hr : ∀ x, J.obj (r x) = x)
    (hJ : ∀ b, r (J.obj b) = b) {L' Y' Q : G ⥤ᵖ C} {L Y X : B ⥤ᵖ C} (hL : J.comp L' = L)
    (hY : J.comp Y' = Y) (hX : J.comp Q = X) (k' : L' ⟶ Y') {k : L ⟶ Y}
    (hk : HEq (J.whiskerLeft k') k) (α₀ : Y' ⟶ Q) {ψ : Y ⟶ X} (hψ : HEq (J.whiskerLeft α₀) ψ)
    {ℓ : Y ⟶ L} {φ : L ⟶ X} (c : k ≫ ℓ ≅ 𝟙 L) (d : ℓ ≫ φ ≅ ψ) :
    ∃ α : L' ⟶ Q, HEq (J.whiskerLeft α) φ := by
  subst hL hY hX
  obtain rfl := eq_of_heq hk
  obtain rfl := eq_of_heq hψ
  have e : J.whiskerLeft (k' ≫ α₀) ≅ φ :=
    (show J.whiskerLeft (k' ≫ α₀) ≅ J.whiskerLeft k' ≫ J.whiskerLeft α₀ from eqToIso rfl) ≪≫
      Bicategory.whiskerLeftIso (J.whiskerLeft k') d.symm ≪≫
      (Bicategory.associator (J.whiskerLeft k') ℓ φ).symm ≪≫ Bicategory.whiskerRightIso c φ ≪≫
        Bicategory.leftUnitor φ
  obtain ⟨α, hα⟩ := exists_strongTrans_whiskerLeft_eq J r hr hJ (k' ≫ α₀) e
  exact ⟨α, heq_of_eq hα⟩

end HodgeAtoms
