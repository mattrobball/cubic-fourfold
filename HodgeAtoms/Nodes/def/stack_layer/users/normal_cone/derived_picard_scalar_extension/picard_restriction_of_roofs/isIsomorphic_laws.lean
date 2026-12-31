module

import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.id
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex

@[expose] public section

set_option linter.style.haveILetI false

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans CategoryTheory.Bicategory

namespace HodgeAtoms.Stack.PicardStackMorphism

universe u v u' v'

variable {B : Type u} [Category.{v} B]
variable {P Q L E : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
variable {M : ∀ X, MonoidalCategory (P.obj X)}
  {N : ∀ X, MonoidalCategory (Q.obj X)}
  {O : ∀ X, MonoidalCategory (L.obj X)}
  {W : ∀ X, MonoidalCategory (E.obj X)}
  {S : ∀ X, letI := M X; SymmetricCategory (P.obj X)}
  {T : ∀ X, letI := N X; SymmetricCategory (Q.obj X)}
  {U : ∀ X, letI := O X; SymmetricCategory (L.obj X)}
  {Z : ∀ X, letI := W X; SymmetricCategory (E.obj X)}
  {R : ∀ {X Y} (f : X ⟶ Y), letI := M X; letI := M Y; (P.map f).toFunctor.Monoidal}
  {R' : ∀ {X Y} (f : X ⟶ Y), letI := N X; letI := N Y; (Q.map f).toFunctor.Monoidal}
  {R'' : ∀ {X Y} (f : X ⟶ Y), letI := O X; letI := O Y; (L.map f).toFunctor.Monoidal}
  {R''' : ∀ {X Y} (f : X ⟶ Y), letI := W X; letI := W Y; (E.map f).toFunctor.Monoidal}

/-- Every additive morphism is isomorphic to itself. -/
theorem IsIsomorphic.refl (f : PicardStackMorphism P Q M N S T R R') : f.IsIsomorphic f := by
  refine ⟨Pseudofunctor.StrongTrans.Modification.id _, fun X => ?_, fun X => ?_⟩
  · exact (inferInstance : IsIso (𝟙 (f.toStrongTrans.app X)))
  · letI := M X; letI := N X; letI := S X; letI := T X; letI := f.braided X
    exact NatTrans.IsMonoidal.id

/-- Isomorphism of additive morphisms is symmetric. -/
theorem IsIsomorphic.symm {f g : PicardStackMorphism P Q M N S T R R'}
    (h : f.IsIsomorphic g) : g.IsIsomorphic f := by
  obtain ⟨e, hi, hm⟩ := h
  let E := Pseudofunctor.StrongTrans.isoMk (F := P) (G := Q) (η := f.toStrongTrans)
    (θ := g.toStrongTrans) (fun a => asIso (e.app a)) (fun φ => e.naturality φ)
  refine ⟨E.inv.as, fun X => ?_, fun X => ?_⟩
  · exact (inferInstance : IsIso (asIso (e.app X)).inv)
  · letI := M X; letI := N X; letI := S X; letI := T X
    letI := f.braided X; letI := g.braided X
    haveI : NatTrans.IsMonoidal (Cat.Hom.toNatIso (asIso (e.app X))).hom := hm X
    exact (inferInstance : NatTrans.IsMonoidal (Cat.Hom.toNatIso (asIso (e.app X))).inv)

/-- Isomorphism of additive morphisms is transitive. -/
theorem IsIsomorphic.trans {f g k : PicardStackMorphism P Q M N S T R R'}
    (h₁ : f.IsIsomorphic g) (h₂ : g.IsIsomorphic k) : f.IsIsomorphic k := by
  obtain ⟨e₁, hi₁, hm₁⟩ := h₁
  obtain ⟨e₂, hi₂, hm₂⟩ := h₂
  refine ⟨e₁.vcomp e₂, fun X => ?_, fun X => ?_⟩
  · exact (inferInstance : IsIso (e₁.app X ≫ e₂.app X))
  · letI := M X; letI := N X; letI := S X; letI := T X
    letI := f.braided X; letI := g.braided X; letI := k.braided X
    haveI := hm₁ X; haveI := hm₂ X
    exact NatTrans.IsMonoidal.comp (e₁.app X).toNatTrans (e₂.app X).toNatTrans

/-- Composition of additive morphisms respects isomorphism in both factors. -/
theorem IsIsomorphic.comp {a a' : PicardStackMorphism P Q M N S T R R'}
    {b b' : PicardStackMorphism Q L N O T U R' R''}
    (ha : a.IsIsomorphic a') (hb : b.IsIsomorphic b') :
    (a.comp b).IsIsomorphic (a'.comp b') := by
  obtain ⟨ea, hai, ham⟩ := ha
  obtain ⟨eb, hbi, hbm⟩ := hb
  refine ⟨Pseudofunctor.StrongTrans.Modification.vcomp
    (Pseudofunctor.StrongTrans.whiskerRight (η := a.toStrongTrans) (θ := a'.toStrongTrans)
      (Pseudofunctor.StrongTrans.Hom.of ea) b.toStrongTrans).as
    (Pseudofunctor.StrongTrans.whiskerLeft a'.toStrongTrans (θ := b.toStrongTrans)
      (ι := b'.toStrongTrans) (Pseudofunctor.StrongTrans.Hom.of eb)).as,
    fun X => ?_, fun X => ?_⟩
  · exact (inferInstance : IsIso (ea.app X ▷ b.toStrongTrans.app X ≫
      a'.toStrongTrans.app X ◁ eb.app X))
  · letI := M X; letI := N X; letI := O X; letI := S X; letI := T X; letI := U X
    letI := a.braided X; letI := a'.braided X; letI := b.braided X; letI := b'.braided X
    haveI := ham X; haveI := hbm X
    exact (inferInstance : NatTrans.IsMonoidal
      (Functor.whiskerRight (ea.app X).toNatTrans (b.toStrongTrans.app X).toFunctor ≫
        Functor.whiskerLeft (a'.toStrongTrans.app X).toFunctor (eb.app X).toNatTrans))

/-- Composition of additive morphisms is associative up to isomorphism. -/
theorem comp_assoc_isIsomorphic (a : PicardStackMorphism P Q M N S T R R')
    (b : PicardStackMorphism Q L N O T U R' R'')
    (c : PicardStackMorphism L E O W U Z R'' R''') :
    ((a.comp b).comp c).IsIsomorphic (a.comp (b.comp c)) := by
  refine ⟨Pseudofunctor.StrongTrans.Hom.as (Pseudofunctor.StrongTrans.associator
    a.toStrongTrans b.toStrongTrans c.toStrongTrans).hom, fun X => ?_, fun X => ?_⟩
  · exact (inferInstance : IsIso (α_ (a.toStrongTrans.app X) (b.toStrongTrans.app X)
      (c.toStrongTrans.app X)).hom)
  · letI := M X; letI := N X; letI := O X; letI := W X
    letI := S X; letI := T X; letI := U X; letI := Z X
    letI := a.braided X; letI := b.braided X; letI := c.braided X
    exact (inferInstance : NatTrans.IsMonoidal (Functor.associator
      (a.toStrongTrans.app X).toFunctor (b.toStrongTrans.app X).toFunctor
      (c.toStrongTrans.app X).toFunctor).hom)

/-- The identity is a left unit for composition up to isomorphism. -/
theorem id_comp_isIsomorphic (a : PicardStackMorphism P Q M N S T R R') :
    (id.comp a).IsIsomorphic a := by
  refine ⟨Pseudofunctor.StrongTrans.Hom.as
    (Pseudofunctor.StrongTrans.leftUnitor a.toStrongTrans).hom, fun X => ?_, fun X => ?_⟩
  · exact (inferInstance : IsIso (λ_ (a.toStrongTrans.app X)).hom)
  · letI := M X; letI := N X; letI := S X; letI := T X
    letI := a.braided X
    exact (inferInstance : NatTrans.IsMonoidal
      (a.toStrongTrans.app X).toFunctor.leftUnitor.hom)

/-- Reindexing along a functor of bases respects isomorphism. -/
theorem IsIsomorphic.reindex {B' : Type*} [Category* B'] (k : B' ⥤ B)
    {a b : PicardStackMorphism P Q M N S T R R'} (h : a.IsIsomorphic b) :
    (a.reindex k).IsIsomorphic (b.reindex k) := by
  obtain ⟨e, hi, hm⟩ := h
  refine ⟨{ app := fun X => e.app (k.toPseudofunctor.obj X),
             naturality := fun φ => e.naturality (k.toPseudofunctor.map φ) },
    fun X => hi _, fun X => hm _⟩

/-- Reindexing a composite is isomorphic to the composite of the reindexed morphisms. -/
theorem reindex_comp_isIsomorphic {B' : Type*} [Category* B'] (k : B' ⥤ B)
    (a : PicardStackMorphism P Q M N S T R R') (b : PicardStackMorphism Q L N O T U R' R'') :
    ((a.comp b).reindex k).IsIsomorphic ((a.reindex k).comp (b.reindex k)) := by
  exact IsIsomorphic.refl _

/-- Reindexing the identity gives a morphism isomorphic to the identity. -/
theorem reindex_id_isIsomorphic {B' : Type*} [Category* B'] (k : B' ⥤ B) :
    ((id : PicardStackMorphism P P M M S S R R).reindex k).IsIsomorphic id := by
  exact IsIsomorphic.refl _

end HodgeAtoms.Stack.PicardStackMorphism
