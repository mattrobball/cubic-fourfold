module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».section_elements_precomp
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import Mathlib.CategoryTheory.Equivalence

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w v₁ v₂ u₁ u₂

/-- Changing the universal section acts by an automorphism of the section functor. -/
theorem sectionElementsPrecomp_changeUniversal
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (p : C ⥤ D) (P : D ⥤ Type w) (s t : (p ⋙ P).sections)
    (hs : (sectionElementsPrecomp p P s).IsEquivalence)
    (ht : (sectionElementsPrecomp p P t).IsEquivalence) :
    ∃ e : P ≅ P, ∀ c, e.hom.app (p.obj c) (s.val c) = t.val c := by
  have descend : ∀ (a b : (p ⋙ P).sections),
      (sectionElementsPrecomp p P a).IsEquivalence →
      ∃ f : P ⟶ P, ∀ c, f.app (p.obj c) (a.val c) = b.val c := by
    intro a b ha
    rw [sectionElementsPrecomp_def] at ha
    let A : C ⥤ P.Elements :=
      { obj := fun c => P.elementsMk (p.obj c) (a.val c)
        map := fun g => Functor.Elements.homMk (p.map g) (a.property g) }
    have : A.IsEquivalence := ha
    let i := fun d (x : P.obj d) => A.objObjPreimageIso (P.elementsMk d x)
    let f : ∀ d, P.obj d → P.obj d := fun d (x : P.obj d) =>
      P.map (i d x).hom.hom (b.val (A.objPreimage (P.elementsMk d x)))
    have formula (c : C) (d : D) (g : p.obj c ⟶ d) :
        f d (P.map g (a.val c)) = P.map g (b.val c) := by
      let x := P.map g (a.val c)
      let j : A.obj c ⟶ P.elementsMk d x := Functor.Elements.homMk g rfl
      obtain ⟨l, hl⟩ := A.map_surjective (j ≫ (i d x).inv)
      have h : p.map l ≫ (i d x).hom.hom = g := by
        change (A.map l ≫ (i d x).hom).hom = j.hom
        rw [hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hb : P.map (p.map l) (b.val c) = b.val _ := b.property l
      exact (congrArg (fun z => P.map (i d x).hom.hom z) hb.symm).trans
        ((P.map_comp_apply _ _ _).symm.trans (congrArg (fun m => P.map m (b.val c)) h))
    refine ⟨{ app := fun d => TypeCat.ofHom (f d), naturality := ?_ }, ?_⟩
    · intro d d' g
      ext x
      change f d' (P.map g x) = P.map g (f d x)
      have hx : P.map (i d x).hom.hom (a.val _) = x := (i d x).hom.map_val
      have h := formula _ d' ((i d x).hom.hom ≫ g)
      rw [P.map_comp_apply, hx, P.map_comp_apply] at h
      exact h
    · intro c
      have h := formula c _ (𝟙 _)
      rw [P.map_id_apply, P.map_id_apply] at h
      exact h
  have unique (a : (p ⋙ P).sections) (ha : (sectionElementsPrecomp p P a).IsEquivalence)
      (f : P ⟶ P) (hf : ∀ c, f.app (p.obj c) (a.val c) = a.val c) : f = 𝟙 P := by
    rw [sectionElementsPrecomp_def] at ha
    let A : C ⥤ P.Elements :=
      { obj := fun c => P.elementsMk (p.obj c) (a.val c)
        map := fun g => Functor.Elements.homMk (p.map g) (a.property g) }
    have : A.IsEquivalence := ha
    ext d x
    let i := A.objObjPreimageIso (P.elementsMk d x)
    have hx : P.map i.hom.hom (a.val _) = x := i.hom.map_val
    have hn := ConcreteCategory.congr_hom (f.naturality i.hom.hom)
      (a.val (A.objPreimage (P.elementsMk d x)))
    change f.app d (P.map i.hom.hom (a.val _)) = P.map i.hom.hom (f.app (p.obj _) (a.val _)) at hn
    rw [hx, hf, hx] at hn
    exact hn
  obtain ⟨f, hf⟩ := descend s t hs
  obtain ⟨g, hg⟩ := descend t s ht
  refine ⟨⟨f, g, unique s hs _ ?_, unique t ht _ ?_⟩, hf⟩
  · intro c
    change g.app _ (f.app _ _) = _
    rw [hf, hg]
  · intro c
    change f.app _ (g.app _ _) = _
    rw [hg, hf]

end HodgeAtoms.Stack
