module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

/-! # Vertical fillers in a Grothendieck construction

For a pseudofunctor `P` with groupoid values, arrows of `∫ P` out of one object are compared by
unique vertical arrows. Hence a vertical transformation of diagrams in `∫ P` is determined by, and
can be prescribed at, an initial index. -/

public section

open CategoryTheory
open scoped Bicategory

universe w z v u

namespace HodgeAtoms.Stack

variable {B : Type u} [Category.{v} B] {P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}
  [∀ b, IsGroupoid (P.obj b)]

/-- Two arrows out of one object of `∫ P` with the same base, up to an equality of targets, differ
by a unique vertical arrow. -/
@[blueprint "grothendieck_vertical_fill"]
theorem groth_existsUnique_vertical {a b c : Pseudofunctor.Grothendieck P} (f : a ⟶ b) (g : a ⟶ c)
    (h : b.base = c.base) (hb : f.base ≫ eqToHom h = g.base) :
    ∃! v : b ⟶ c, v.base = eqToHom h ∧ f ≫ v = g := by
  rcases b with ⟨b, y⟩
  rcases c with ⟨c, x⟩
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, γ⟩
  dsimp only at h
  subst h
  dsimp only at hb
  rw [eqToHom_refl] at hb
  have hg : f = g := (Category.comp_id f).symm.trans hb
  subst hg
  have : IsIso ((P.map (𝟙 b).toLoc).toFunctor.map φ) := inferInstance
  have hz : (P.map (f ≫ 𝟙 b).toLoc).toFunctor.obj a.fiber =
      (P.map f.toLoc).toFunctor.obj a.fiber := by rw [Category.comp_id]
  let F : a ⟶ (⟨b, y⟩ : Pseudofunctor.Grothendieck P) := ⟨f, φ⟩
  let Γ : a ⟶ (⟨b, x⟩ : Pseudofunctor.Grothendieck P) := ⟨f, γ⟩
  let V : (⟨b, y⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨b, x⟩ :=
    ⟨𝟙 b, inv ((P.map (𝟙 b).toLoc).toFunctor.map φ) ≫
      inv ((P.mapComp f.toLoc (𝟙 b).toLoc).hom.toNatTrans.app a.fiber) ≫ eqToHom hz ≫ γ⟩
  have hcomp : F ≫ V = Γ := by
    apply Pseudofunctor.Grothendieck.Hom.ext
    · simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, F, V, Γ, IsIso.hom_inv_id_assoc]
      exact (eqToHom_trans_assoc _ _ _).trans (by simp)
    · exact Category.comp_id f
  refine ⟨V, ⟨rfl, hcomp⟩, ?_⟩
  · rintro v ⟨hv, hv'⟩
    exact groth_cancel F _ _ (hv.trans rfl) (hv'.trans hcomp.symm)

private lemma comp_eqToHom_of_eq {C : Type*} [Category* C] {a b c d : C} {m : a ⟶ c} {n : b ⟶ d}
    {h₁ : a = b} {h₂ : d = c} (e : m = eqToHom h₁ ≫ n ≫ eqToHom h₂) (h₃ : c = d) :
    m ≫ eqToHom h₃ = eqToHom h₁ ≫ n := by
  subst h₁ h₂
  simpa using e

/-- Vertical transformations of diagrams in `∫ P` are prescribed freely and uniquely at an
initial index. -/
@[blueprint "grothendieck_vertical_transformation_at_initial"]
theorem groth_existsUnique_vertical_natTrans {L : Type*} [Category* L] {o : L}
    (ho : Limits.IsInitial o) (x y : L ⥤ Pseudofunctor.Grothendieck P)
    (h : x ⋙ Pseudofunctor.Grothendieck.forget P = y ⋙ Pseudofunctor.Grothendieck.forget P)
    (δ : x.obj o ⟶ y.obj o) (hδ : δ.base = eqToHom (Functor.congr_obj h o)) :
    ∃! ξ : x ⟶ y, (∀ l, (ξ.app l).base = eqToHom (Functor.congr_obj h l)) ∧ ξ.app o = δ := by
  have hbase : ∀ {l l' : L} (m : l ⟶ l'), (x.map m).base ≫ eqToHom (Functor.congr_obj h l') =
      eqToHom (Functor.congr_obj h l) ≫ (y.map m).base := by
    intro l l' m
    exact comp_eqToHom_of_eq (Functor.congr_hom h m) _
  have hfill := fun l => groth_existsUnique_vertical (x.map (ho.to l)) (δ ≫ y.map (ho.to l))
    (Functor.congr_obj h l) 
    ((hbase (ho.to l)).trans (congrArg (· ≫ (y.map (ho.to l)).base) hδ.symm))
  choose ξ hξ hu using hfill
  refine ⟨⟨ξ, ?_⟩, ⟨fun l => (hξ l).1, ?_⟩, ?_⟩
  · intro l l' m
    refine groth_cancel (x.map (ho.to l)) _ _ ?_ ?_
    · exact (congrArg ((x.map m).base ≫ ·) (hξ l').1).trans
        ((hbase m).trans (congrArg (· ≫ (y.map m).base) (hξ l).1.symm))
    · rw [← Category.assoc, ← x.map_comp, ho.hom_ext (ho.to l ≫ m) (ho.to l'), (hξ l').2,
        ← Category.assoc, (hξ l).2, Category.assoc, ← y.map_comp,
        ho.hom_ext (ho.to l ≫ m) (ho.to l')]
  · symm
    apply hu
    have e : ho.to o = 𝟙 o := ho.hom_ext _ _
    exact ⟨hδ, by rw [e, x.map_id, y.map_id, Category.id_comp, Category.comp_id]⟩
  · rintro ζ ⟨hζ, hζ'⟩
    exact NatTrans.ext (funext fun l => hu l _ ⟨hζ l, by rw [ζ.naturality, hζ']⟩)

end HodgeAtoms.Stack
