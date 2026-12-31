module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Groupoid

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- In one fibre, the full and essentially surjective parts of the
self-intersection criterion say exactly that every arrow between images
has a unique expression as a label followed by an original arrow. -/
theorem label_bijective_iff_fibre_square
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Quiver.IsThin B] [IsGroupoid C]
    (discrete : ∀ {a b : A}, (a ⟶ b) → a = b)
    (F : A ⥤ B) (G : C ⥤ B) (T : C ⥤ D)
    (d : ∀ z : CategoricalPullback F G, T.obj z.snd ⟶ T.obj z.snd)
    (nat : ∀ {z z' : CategoricalPullback F G} (f : z ⟶ z'),
      T.map f.snd ≫ d z' = d z ≫ T.map f.snd) :
    (∀ x y : C, Function.Bijective (fun v : (Σ a, F.obj a ≅ G.obj x) × (x ⟶ y) =>
      (show T.obj x ⟶ T.obj x from d ⟨v.1.1, x, v.1.2⟩) ≫ T.map v.2)) ↔
    (∀ (z z' : CategoricalPullback F G) (a b : z.snd ⟶ z'.snd),
      T.map a ≫ d z' = d z ≫ T.map b →
        ∃ f : z ⟶ z', f.snd = a ∧ f.snd = b) ∧
    (∀ (x y : C) (k : T.obj x ⟶ T.obj y),
      ∃ (z : CategoricalPullback F G) (a : z.snd ⟶ x) (b : z.snd ⟶ y),
        T.map a ≫ k = d z ≫ T.map b) := by
  constructor
  · intro h
    constructor
    · intro z z' a b hab
      let e := z'.iso ≪≫ G.mapIso (asIso a).symm
      let w : CategoricalPullback F G := ⟨z'.fst, z.snd, e⟩
      let l : w ⟶ z' := ⟨𝟙 _, a, Subsingleton.elim _ _⟩
      have hn : T.map a ≫ d z' = d w ≫ T.map a := nat l
      have eq : (⟨z'.fst, e⟩, a) = ((⟨z.fst, z.iso⟩, b) :
          (Σ i, F.obj i ≅ G.obj z.snd) × (z.snd ⟶ z'.snd)) :=
        (h z.snd z'.snd).injective (hn.symm.trans hab)
      have he : z'.fst = z.fst := congrArg (fun v => v.1.1) eq
      exact ⟨⟨eqToHom he.symm, a, Subsingleton.elim _ _⟩, rfl, congrArg Prod.snd eq⟩
    · intro x y k
      obtain ⟨⟨⟨i, e⟩, f⟩, hf⟩ := (h x y).surjective k
      refine ⟨⟨i, x, e⟩, 𝟙 x, f, ?_⟩
      rw [T.map_id, Category.id_comp]
      exact hf.symm
  · rintro ⟨full, ess⟩ x y
    constructor
    · rintro ⟨⟨i, e⟩, f⟩ ⟨⟨j, e'⟩, g⟩ eq
      let z : CategoricalPullback F G := ⟨i, x, e⟩
      let z' : CategoricalPullback F G := ⟨j, x, e'⟩
      change d z ≫ T.map f = d z' ≫ T.map g at eq
      have h : T.map (𝟙 x) ≫ d z' = d z ≫ T.map (f ≫ inv g) := by
        rw [T.map_id, Category.id_comp, T.map_comp, T.map_inv, ← Category.assoc, eq,
          Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      obtain ⟨l, hl, hl'⟩ := full z z' _ _ h
      have hij : i = j := discrete l.fst
      have hfg : f = g := by
        have h' : 𝟙 x = f ≫ inv g := hl.symm.trans hl'
        simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
          using (congrArg (fun k => k ≫ g) h').symm
      apply Prod.ext _ hfg
      subst j
      have he : e = e' := Iso.ext (Subsingleton.elim _ _)
      rw [he]
    · intro k
      obtain ⟨z, a, b, hab⟩ := ess x y k
      let e := z.iso ≪≫ G.mapIso (asIso a)
      let w : CategoricalPullback F G := ⟨z.fst, x, e⟩
      let l : z ⟶ w := ⟨𝟙 _, a, Subsingleton.elim _ _⟩
      have hn : T.map a ≫ d w = d z ≫ T.map a := nat l
      refine ⟨(⟨z.fst, e⟩, inv a ≫ b), ?_⟩
      change d w ≫ T.map (inv a ≫ b) = k
      apply (cancel_epi (T.map a)).mp
      rw [← Category.assoc, hn, Category.assoc, ← T.map_comp, IsIso.hom_inv_id_assoc, hab]

end HodgeAtoms.Stack
