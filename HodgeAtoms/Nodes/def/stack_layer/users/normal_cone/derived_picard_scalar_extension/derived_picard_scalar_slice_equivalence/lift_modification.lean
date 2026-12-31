module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

set_option linter.style.haveILetI false

open CategoryTheory Bicategory MonoidalCategory

namespace HodgeAtoms.Stack

universe u v u' v'

section Components

variable {B : Type u} [Category.{v} B] {P Q L : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}

/-- The naturality of a modification, on objects. -/
theorem modification_naturality_app {a b : Pseudofunctor.StrongTrans P Q}
    (e : Pseudofunctor.StrongTrans.Modification a b) {X Y : LocallyDiscrete B} (f : X ⟶ Y)
    (x : P.obj X) :
    (e.app Y).toNatTrans.app ((P.map f).toFunctor.obj x) ≫ (b.naturality f).hom.toNatTrans.app x =
      (a.naturality f).hom.toNatTrans.app x ≫
        (Q.map f).toFunctor.map ((e.app X).toNatTrans.app x) := by
  have h := congrArg (fun t => t.toNatTrans.app x) (e.naturality f)
  exact h

private theorem comp_eq_of_comp_mono {K : Type*} [Category* K] {A₁ A₂ A₃ A₄ A₅ A₆ : K}
    {e₁ : A₁ ⟶ A₂} {r : A₂ ⟶ A₃} {n : A₃ ⟶ A₄} {e₂ : A₁ ⟶ A₅} {t : A₅ ⟶ A₃} {n' : A₅ ⟶ A₆}
    {l : A₆ ⟶ A₄} (hn : Mono n) (h : e₁ ≫ r ≫ n = (e₂ ≫ n') ≫ l) (hk : t ≫ n = n' ≫ l) :
    e₁ ≫ r = e₂ ≫ t := by
  rw [← cancel_mono n, Category.assoc, Category.assoc, h, Category.assoc, hk]

/-- A modification between composites with a transformation whose components are full and faithful
comes from a modification between the first factors. -/
theorem exists_modification_of_vcomp {a b : Pseudofunctor.StrongTrans P Q}
    {k : Pseudofunctor.StrongTrans Q L} (hf : ∀ X, (k.app X).toFunctor.Full)
    (hf' : ∀ X, (k.app X).toFunctor.Faithful)
    (E : Pseudofunctor.StrongTrans.Modification (a.vcomp k) (b.vcomp k)) :
    ∃ e : Pseudofunctor.StrongTrans.Modification a b, ∀ X x,
      (k.app X).toFunctor.map ((e.app X).toNatTrans.app x) = (E.app X).toNatTrans.app x := by
  let c : ∀ X, a.app X ⟶ b.app X := fun X =>
    Cat.Hom₂.ofNatTrans
    { app := fun x => (k.app X).toFunctor.preimage ((E.app X).toNatTrans.app x)
      naturality := fun x y f => (k.app X).toFunctor.map_injective (by
        have h := (E.app X).toNatTrans.naturality f
        exact (Functor.map_comp _ _ _).trans
          ((congrArg (fun t => _ ≫ t) ((k.app X).toFunctor.map_preimage _)).trans
            (h.trans ((congrArg (fun t => t ≫ _) ((k.app X).toFunctor.map_preimage _).symm).trans
              (Functor.map_comp _ _ _).symm)))) }
  have hc : ∀ X x, (k.app X).toFunctor.map ((c X).toNatTrans.app x) = (E.app X).toNatTrans.app x :=
    fun X x => (k.app X).toFunctor.map_preimage _
  refine ⟨{ app := c, naturality := fun {X Y} f => ?_ }, hc⟩
  apply Cat.Hom₂.ext
  ext x
  have goal : (c Y).toNatTrans.app ((P.map f).toFunctor.obj x) ≫
      (b.naturality f).hom.toNatTrans.app x =
      (a.naturality f).hom.toNatTrans.app x ≫
        (Q.map f).toFunctor.map ((c X).toNatTrans.app x) := by
    apply (k.app Y).toFunctor.map_injective
    have hE : (k.app Y).toFunctor.map ((c Y).toNatTrans.app ((P.map f).toFunctor.obj x)) ≫
        (k.app Y).toFunctor.map ((b.naturality f).hom.toNatTrans.app x) ≫
          (k.naturality f).hom.toNatTrans.app ((b.app X).toFunctor.obj x) =
        ((k.app Y).toFunctor.map ((a.naturality f).hom.toNatTrans.app x) ≫
          (k.naturality f).hom.toNatTrans.app ((a.app X).toFunctor.obj x)) ≫
          (L.map f).toFunctor.map ((k.app X).toFunctor.map ((c X).toNatTrans.app x)) :=
      ((congrArg (fun t => t ≫ _) (hc Y _)).trans
        (congrArg (fun t => _ ≫ t) (Pseudofunctor.StrongTrans.comp_naturality_hom_app b k f x)).symm).trans
        ((modification_naturality_app E f x).trans
          ((congrArg (fun t => t ≫ _) (Pseudofunctor.StrongTrans.comp_naturality_hom_app a k f x)).trans
            (congrArg (fun t => _ ≫ (L.map f).toFunctor.map t) (hc X x)).symm))
    have hk := (k.naturality f).hom.toNatTrans.naturality ((c X).toNatTrans.app x)
    have hi : IsIso ((k.naturality f).hom.toNatTrans.app ((b.app X).toFunctor.obj x)) :=
      ⟨(k.naturality f).inv.toNatTrans.app _,
        (Cat.Hom.toNatIso (k.naturality f)).hom_inv_id_app _,
        (Cat.Hom.toNatIso (k.naturality f)).inv_hom_id_app _⟩
    exact (Functor.map_comp _ _ _).trans
      ((comp_eq_of_comp_mono inferInstance hE hk).trans (Functor.map_comp _ _ _).symm)
  exact goal

end Components

section Monoidal

variable {M N K : Type*} [Category* M] [Category* N] [Category* K] [MonoidalCategory M]
  [MonoidalCategory N] [MonoidalCategory K]

/-- A transformation between monoidal functors is monoidal when it is so after a faithful monoidal
functor. -/
theorem isMonoidal_of_comp_faithful {F G : M ⥤ N} [F.LaxMonoidal] [G.LaxMonoidal] {T : N ⥤ K}
    [T.Monoidal] [T.Faithful] (e : F ⟶ G) (E : F ⋙ T ⟶ G ⋙ T)
    (hE : ∀ x, T.map (e.app x) = E.app x) [NatTrans.IsMonoidal E] : NatTrans.IsMonoidal e where
  unit := T.map_injective (by
    have h := NatTrans.IsMonoidal.unit (τ := E)
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, ← hE, Category.assoc,
      ← T.map_comp] at h
    exact (cancel_epi _).1 h)
  tensor x y := T.map_injective (by
    have h := NatTrans.IsMonoidal.tensor (τ := E) x y
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, ← hE, ← hE, ← hE, Category.assoc,
      ← T.map_comp, Functor.LaxMonoidal.μ_natural_assoc, ← T.map_comp] at h
    exact (cancel_epi _).1 h)

end Monoidal

namespace PicardStackMorphism

variable {B : Type u} [Category.{v} B] {P Q L : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
variable {M : ∀ X, MonoidalCategory (P.obj X)}
  {N : ∀ X, MonoidalCategory (Q.obj X)}
  {O : ∀ X, MonoidalCategory (L.obj X)}
  {S : ∀ X, letI := M X; SymmetricCategory (P.obj X)}
  {T : ∀ X, letI := N X; SymmetricCategory (Q.obj X)}
  {U : ∀ X, letI := O X; SymmetricCategory (L.obj X)}
  {R : ∀ {X Y} (f : X ⟶ Y), letI := M X; letI := M Y; (P.map f).toFunctor.Monoidal}
  {R' : ∀ {X Y} (f : X ⟶ Y), letI := N X; letI := N Y; (Q.map f).toFunctor.Monoidal}
  {R'' : ∀ {X Y} (f : X ⟶ Y), letI := O X; letI := O Y; (L.map f).toFunctor.Monoidal}

/-- An invertible monoidal modification between composites with an additive morphism whose
components are full and faithful comes from one between the first factors. -/
theorem exists_modification_of_comp {a b : PicardStackMorphism P Q M N S T R R'}
    {k : PicardStackMorphism Q L N O T U R' R''} (hf : ∀ X, (k.toStrongTrans.app X).toFunctor.Full)
    (hf' : ∀ X, (k.toStrongTrans.app X).toFunctor.Faithful)
    (E : Pseudofunctor.StrongTrans.Modification (a.comp k).toStrongTrans (b.comp k).toStrongTrans)
    (hE : ∀ X, IsIso (E.app X))
    (hm : ∀ X, letI := M X; letI := O X; letI := S X; letI := U X
      letI := (a.comp k).braided X; letI := (b.comp k).braided X
      NatTrans.IsMonoidal (E.app X).toNatTrans) :
    ∃ e : Pseudofunctor.StrongTrans.Modification a.toStrongTrans b.toStrongTrans,
      (∀ X, IsIso (e.app X)) ∧
      (∀ X, letI := M X; letI := N X; letI := S X; letI := T X
        letI := a.braided X; letI := b.braided X
        NatTrans.IsMonoidal (e.app X).toNatTrans) ∧
      ∀ X x, (k.toStrongTrans.app X).toFunctor.map ((e.app X).toNatTrans.app x) =
        (E.app X).toNatTrans.app x := by
  obtain ⟨e, he⟩ := exists_modification_of_vcomp (a := a.toStrongTrans) (b := b.toStrongTrans)
    (k := k.toStrongTrans) hf hf' E
  refine ⟨e, fun X => ?_, fun X => ?_, he⟩
  · have hi : ∀ x, IsIso ((e.app X).toNatTrans.app x) := fun x => by
      have h1 : IsIso ((E.app X).toNatTrans.app x) :=
        inferInstanceAs (IsIso ((Cat.Hom.toNatIso (@asIso _ _ _ _ (E.app X) (hE X))).hom.app x))
      have h2 : IsIso ((k.toStrongTrans.app X).toFunctor.map ((e.app X).toNatTrans.app x)) := by
        rw [he]; exact h1
      have := hf X; have := hf' X
      exact isIso_of_reflects_iso _ (k.toStrongTrans.app X).toFunctor
    have hn : IsIso (e.app X).toNatTrans := NatIso.isIso_of_isIso_app _
    exact inferInstanceAs (IsIso (Cat.Hom.isoMk (@asIso _ _ _ _ (e.app X).toNatTrans hn)).hom)
  · letI := M X; letI := N X; letI := O X; letI := S X; letI := T X; letI := U X
    letI := a.braided X; letI := b.braided X; letI := k.braided X
    have := hf' X
    have h : NatTrans.IsMonoidal
        (F₁ := (a.toStrongTrans.app X).toFunctor ⋙ (k.toStrongTrans.app X).toFunctor)
        (F₂ := (b.toStrongTrans.app X).toFunctor ⋙ (k.toStrongTrans.app X).toFunctor)
        (E.app X).toNatTrans := hm X
    exact isMonoidal_of_comp_faithful (T := (k.toStrongTrans.app X).toFunctor)
      (e.app X).toNatTrans (E.app X).toNatTrans (he X)

end PicardStackMorphism

end HodgeAtoms.Stack
