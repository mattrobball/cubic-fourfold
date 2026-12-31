module

public import HodgeAtoms.Nodes.def.section_elements_precomp
import HodgeAtoms.Nodes.def.section_elements_precomp.api

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Iterated categories of elements represent a product, with the prescribed coordinates. -/
theorem sectionElementsPrecomp_pair {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (p : A ⥤ B) (q : B ⥤ C) (r : A ⥤ C) (hr : r = p ⋙ q)
    (P Q R : C ⥤ Type*) (s : (p ⋙ q ⋙ P).sections) (t : (q ⋙ Q).sections)
    (hs : (sectionElementsPrecomp p (q ⋙ P) s).IsEquivalence)
    (ht : (sectionElementsPrecomp q Q t).IsEquivalence)
    (e : ∀ c, R.obj c ≃ P.obj c × Q.obj c)
    (he : ∀ {c d} (f : c ⟶ d) (x : R.obj c),
      e d (R.map f x) = (P.map f (e c x).1, Q.map f (e c x).2)) :
    ∃ u : (r ⋙ R).sections, (sectionElementsPrecomp r R u).IsEquivalence ∧
      ∀ a, HEq (e (r.obj a) (u.val a)).1 (s.val a) ∧
        HEq (e (r.obj a) (u.val a)).2 (t.val (p.obj a)) := by
  subst r
  let u : ((p ⋙ q) ⋙ R).sections :=
    ⟨fun a => (e _).symm (s.val a, t.val (p.obj a)), by
      intro a b f
      apply (e (q.obj (p.obj b))).injective
      rw [Functor.comp_map, he, Equiv.apply_symm_apply]
      erw [Equiv.apply_symm_apply]
      exact Prod.ext (s.property f) (t.property (p.map f))⟩
  have hu (a : A) : e (q.obj (p.obj a)) (u.val a) = (s.val a, t.val (p.obj a)) :=
    Equiv.apply_symm_apply _ _
  refine ⟨u, ?_, fun a => ⟨heq_of_eq (congrArg Prod.fst (hu a)),
    heq_of_eq (congrArg Prod.snd (hu a))⟩⟩
  rw [sectionElementsPrecomp_def] at hs ht ⊢
  let S : A ⥤ (q ⋙ P).Elements :=
    { obj := fun a => (q ⋙ P).elementsMk (p.obj a) (s.val a)
      map := fun f => Functor.Elements.homMk (p.map f) (s.property f) }
  let T : B ⥤ Q.Elements :=
    { obj := fun b => Q.elementsMk (q.obj b) (t.val b)
      map := fun f => Functor.Elements.homMk (q.map f) (t.property f) }
  have : S.IsEquivalence := hs
  have : T.IsEquivalence := ht
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro a b f g h
    apply S.map_injective
    apply Functor.Elements.Hom.ext
    apply T.map_injective
    have hh := congrArg Functor.Elements.Hom.hom h
    exact Functor.Elements.Hom.ext hh
  · intro a b f
    have h : R.map (show q.obj (p.obj a) ⟶ q.obj (p.obj b) from f.hom) (u.val a) = u.val b :=
      f.map_val
    have h' := congrArg (e (q.obj (p.obj b))) h
    rw [he, hu, hu] at h'
    let g : T.obj (p.obj a) ⟶ T.obj (p.obj b) := Functor.Elements.homMk f.hom (congrArg Prod.snd h')
    obtain ⟨i, hi⟩ := T.map_surjective g
    have eq : q.map i = f.hom := congrArg Functor.Elements.Hom.hom hi
    let j : S.obj a ⟶ S.obj b := Functor.Elements.homMk i (by
      change P.map (q.map i) (s.val a) = s.val b
      rw [eq]
      exact congrArg Prod.fst h')
    obtain ⟨l, hl⟩ := S.map_surjective j
    have eq' : p.map l = i := congrArg Functor.Elements.Hom.hom hl
    exact ⟨l, Functor.Elements.Hom.ext ((congrArg q.map eq').trans eq)⟩
  · intro z
    let y := Q.elementsMk z.obj (e _ z.val).2
    let b := T.objPreimage y
    let j : q.obj b ≅ z.obj := (Functor.Elements.π Q).mapIso (T.objObjPreimageIso y)
    let x := (q ⋙ P).elementsMk b (P.map j.inv (e _ z.val).1)
    let a := S.objPreimage x
    let i : p.obj a ≅ b := (Functor.Elements.π (q ⋙ P)).mapIso (S.objObjPreimageIso x)
    refine ⟨a, ⟨Functor.Elements.isoMk (q.mapIso i ≪≫ j) ?_⟩⟩
    change R.map (q.map i.hom ≫ j.hom) (u.val a) = z.val
    apply (e _).injective
    rw [he, hu]
    have h₁ : P.map (q.map i.hom) (s.val a) = P.map j.inv (e _ z.val).1 :=
      (S.objObjPreimageIso x).hom.map_val
    have h₂ : Q.map j.hom (t.val b) = (e _ z.val).2 :=
      (T.objObjPreimageIso y).hom.map_val
    apply Prod.ext
    · change P.map _ (s.val a) = _
      rw [Functor.map_comp, ConcreteCategory.comp_apply, h₁, Functor.map_inv_hom'_apply]
    · change Q.map _ (t.val (p.obj a)) = _
      rw [Functor.map_comp, ConcreteCategory.comp_apply]
      exact (congrArg (Q.map j.hom) (t.property i.hom)).trans h₂

end HodgeAtoms.Stack
