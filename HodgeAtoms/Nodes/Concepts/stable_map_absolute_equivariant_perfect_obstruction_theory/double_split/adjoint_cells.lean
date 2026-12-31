module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Identities between inverse images checked on direct images -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]

/-- A transpose along the target of a transformation of left adjoints, followed by the conjugate
transformation, is the transpose along its source. -/
theorem homEquiv_conjugate_app {L L' : A ⥤ B} {R R' : B ⥤ A} (a : L ⊣ R) (a' : L' ⊣ R')
    (η : L ⟶ L') {X : A} {F : B} (u : L'.obj X ⟶ F) :
    a.homEquiv X F (η.app X ≫ u) = a'.homEquiv X F u ≫ (conjugateEquiv a' a η).app F := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (conjugateEquiv a' a η).naturality, ← Category.assoc, unit_conjugateEquiv, Category.assoc,
    ← Functor.map_comp]

/-- The transpose along a composite of adjunctions is the iterated transpose. -/
theorem adjunctionComp_homEquiv_app {L : A ⥤ B} {R : B ⥤ A} {L' : B ⥤ C} {R' : C ⥤ B} (a : L ⊣ R)
    (a' : L' ⊣ R') {X : A} {F : C} (u : L'.obj (L.obj X) ⟶ F) :
    (a.comp a').homEquiv X F u = a.homEquiv X _ (a'.homEquiv _ F u) := by
  rw [Adjunction.comp_homEquiv]; rfl

/-- Transposing along the identity adjunction does nothing. -/
theorem adjunctionId_homEquiv_app {X F : A} (u : X ⟶ F) :
    (Adjunction.id (C := A)).homEquiv X F u = u := by
  rw [Adjunction.homEquiv_unit]; exact Category.id_comp _

variable {s : A ⥤ B} {sR : B ⥤ A} (as : s ⊣ sR) {m : B ⥤ D} {mR : D ⥤ B} (am : m ⊣ mR)
  {d : D ⥤ B} {dR : B ⥤ D} (ad : d ⊣ dR) {n : A ⥤ C} {nR : C ⥤ A} (an : n ⊣ nR)
  {t : C ⥤ D} {tR : D ⥤ C} (at' : t ⊣ tR) {v : C ⥤ A} {vR : A ⥤ C} (av : v ⊣ vR)

/-- Cells between composites of left adjoints, first form: the pasting of a square, a second
square and a retraction is a retraction, if it is so for the right adjoints. -/
theorem retraction_cell_of_direct (q : s ⋙ m ⟶ n ⋙ t) (g : t ⋙ d ⟶ v ⋙ s)
    (e : n ⋙ v ⟶ 𝟭 A) (e' : m ⋙ d ⟶ 𝟭 B)
    (h : ∀ F : B, (conjugateEquiv Adjunction.id (an.comp av) e).app (sR.obj F) ≫
      nR.map ((conjugateEquiv (av.comp as) (at'.comp ad) g).app F) ≫
        (conjugateEquiv (an.comp at') (as.comp am) q).app (dR.obj F) =
      sR.map ((conjugateEquiv Adjunction.id (am.comp ad) e').app F)) (X : A) :
    d.map (q.app X) ≫ g.app (n.obj X) ≫ s.map (e.app X) = e'.app (s.obj X) := by
  have hq := homEquiv_conjugate_app (as.comp am) (an.comp at') q (X := X)
    (ad.homEquiv _ _ (g.app (n.obj X) ≫ s.map (e.app X)))
  have hg := homEquiv_conjugate_app (at'.comp ad) (av.comp as) g (X := n.obj X)
    (s.map (e.app X))
  have he := homEquiv_conjugate_app (an.comp av) Adjunction.id e (X := X) (as.homEquiv X _ (𝟙 _))
  have he' := homEquiv_conjugate_app (am.comp ad) Adjunction.id e' (X := s.obj X) (𝟙 _)
  have hs : as.homEquiv _ _ (s.map (e.app X)) = e.app X ≫ as.homEquiv X _ (𝟙 (s.obj X)) :=
    (congrArg (as.homEquiv _ _) (Category.comp_id (s.map (e.app X))).symm).trans
      (as.homEquiv_naturality_left (e.app X) (𝟙 (s.obj X)))
  apply (ad.homEquiv _ _).injective
  apply (am.homEquiv _ _).injective
  apply (as.homEquiv _ _).injective
  rw [adjunctionComp_homEquiv_app, adjunctionComp_homEquiv_app] at hq hg
  rw [adjunctionComp_homEquiv_app, adjunctionId_homEquiv_app, Category.comp_id] at he'
  rw [adjunctionComp_homEquiv_app, adjunctionId_homEquiv_app] at he
  dsimp only [Functor.comp_obj, Functor.id_obj] at hq hg he he' hs ⊢
  rw [Adjunction.homEquiv_naturality_left]
  refine hq.trans ?_
  rw [hg, hs, Adjunction.homEquiv_naturality_right, he, he', Category.assoc, Category.assoc, h _]
  exact (Adjunction.homEquiv_naturality_right _ _ _).symm

variable {k : B ⥤ A} {kR : A ⥤ B} (ak : k ⊣ kR)

/-- Cells between composites of left adjoints, second form: the pasting of three squares and a
retraction is a retraction, if it is so for the right adjoints. -/
theorem retraction_cell_of_direct' (q : s ⋙ m ⟶ n ⋙ t) (g : t ⋙ d ⟶ v ⋙ s)
    (f : n ⋙ v ⟶ s ⋙ k) (e : k ⋙ s ⟶ 𝟭 B) (e' : m ⋙ d ⟶ 𝟭 B)
    (h : ∀ F : B, sR.map ((conjugateEquiv Adjunction.id (ak.comp as) e).app F) ≫
      (conjugateEquiv (as.comp ak) (an.comp av) f).app (sR.obj F) ≫
      nR.map ((conjugateEquiv (av.comp as) (at'.comp ad) g).app F) ≫
        (conjugateEquiv (an.comp at') (as.comp am) q).app (dR.obj F) =
      sR.map ((conjugateEquiv Adjunction.id (am.comp ad) e').app F)) (X : A) :
    d.map (q.app X) ≫ g.app (n.obj X) ≫ s.map (f.app X) ≫ e.app (s.obj X) = e'.app (s.obj X) := by
  have hq := homEquiv_conjugate_app (as.comp am) (an.comp at') q (X := X)
    (ad.homEquiv _ _ (g.app (n.obj X) ≫ s.map (f.app X) ≫ e.app (s.obj X)))
  have hg := homEquiv_conjugate_app (at'.comp ad) (av.comp as) g (X := n.obj X)
    (s.map (f.app X) ≫ e.app (s.obj X))
  have hf := homEquiv_conjugate_app (an.comp av) (as.comp ak) f (X := X)
    (as.homEquiv _ _ (e.app (s.obj X)))
  have he := homEquiv_conjugate_app (ak.comp as) Adjunction.id e (X := s.obj X) (𝟙 _)
  have he' := homEquiv_conjugate_app (am.comp ad) Adjunction.id e' (X := s.obj X) (𝟙 _)
  apply (ad.homEquiv _ _).injective
  apply (am.homEquiv _ _).injective
  apply (as.homEquiv _ _).injective
  rw [adjunctionComp_homEquiv_app, adjunctionComp_homEquiv_app] at hq hg hf
  rw [adjunctionComp_homEquiv_app, adjunctionId_homEquiv_app, Category.comp_id] at he he'
  dsimp only [Functor.comp_obj, Functor.id_obj] at hq hg hf he he' ⊢
  rw [Adjunction.homEquiv_naturality_left]
  refine hq.trans ?_
  rw [hg, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, hf, he, he',
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  simp only [Category.assoc]
  exact congrArg (as.homEquiv X _ (𝟙 _) ≫ ·) (h _)

end HodgeAtoms.Stack
