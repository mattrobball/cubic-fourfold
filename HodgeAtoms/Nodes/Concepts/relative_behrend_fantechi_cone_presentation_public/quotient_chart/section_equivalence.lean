module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».section_elements_precomp
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Basic
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.section_total
import HodgeAtoms.Nodes.«def».section_elements_precomp.api

/-! # A category representing a sheaf is equivalent to its total category of sections -/

public section

universe w v u v' u'

open CategoryTheory Bicategory Opposite

namespace HodgeAtoms.Stack

set_option hygiene false in
local notation "SectionsOf(" B ")" =>
  ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).comp
    (catObjectULift.{max u v})).comp (catULift.{max u v})

/-- Let `P : D ⥤ C` be a functor with a section of `F` over it that identifies `D` with the
category of elements of `F`, where `F` underlies an abelian sheaf `B`. A functor from `D` to the
total category of sections of `B` over `P` that sends `y` to the given section at `y` is an
equivalence. -/
theorem isEquivalence_of_represents_sections {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (B : Sheaf J AddCommGrpCat.{w})
    {D : Type u'} [Category.{v'} D] (P : D ⥤ C) (F : Cᵒᵖ ⥤ Type w)
    (hF : F = B.obj ⋙ forget AddCommGrpCat)
    (s : (P.op ⋙ F).sections) (hs : (sectionElementsPrecomp P.op F s).IsEquivalence)
    (S : D ⥤ Pseudofunctor.CoGrothendieck SectionsOf(B))
    (hS : S ⋙ Pseudofunctor.CoGrothendieck.forget _ = P)
    (hu : ∀ y, HEq (pt (B.obj ⋙ forget AddCommGrpCat) (T := (S.obj y).base) (show ULift.{max u v}
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
        ⟨op (S.obj y).base⟩) from (S.obj y).fiber).down) (s.1 (op y))) : S.IsEquivalence := by
  subst hF
  subst hS
  rw [sectionElementsPrecomp_def] at hs
  let N : Dᵒᵖ ⥤ (B.obj ⋙ forget AddCommGrpCat).Elements :=
    { obj := fun y => (B.obj ⋙ forget AddCommGrpCat).elementsMk
        ((S ⋙ Pseudofunctor.CoGrothendieck.forget _).op.obj y) (s.val y)
      map := fun f => Functor.Elements.homMk
        ((S ⋙ Pseudofunctor.CoGrothendieck.forget _).op.map f) (s.property f) }
  have hN : N.IsEquivalence := hs
  have hu' : ∀ y, pt (B.obj ⋙ forget AddCommGrpCat) (T := (S.obj y).base) (show ULift.{max u v}
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
        ⟨op (S.obj y).base⟩) from (S.obj y).fiber).down = s.1 (op y) := fun y => eq_of_heq (hu y)
  have hfaith : S.Faithful := ⟨fun {y y'} f g h => by
    have h1 : N.map f.op = N.map g.op := by
      apply Functor.Elements.Hom.ext
      exact congrArg (fun k : S.obj y ⟶ S.obj y' => k.base.op) h
    exact Quiver.Hom.op_inj (N.map_injective h1)⟩
  have hfull : S.Full := ⟨fun {y y'} k => by
    have hk : (B.obj ⋙ forget AddCommGrpCat).map k.base.op (s.1 (op y')) = s.1 (op y) := by
      rw [← hu', ← hu']
      exact (sectionTotal_hom_eq B k).symm
    let t : N.obj (op y') ⟶ N.obj (op y) := Functor.Elements.homMk k.base.op hk
    refine ⟨(N.preimage t).unop, sectionTotal_hom_ext B _ _ ?_⟩
    have h := congrArg (fun q => q.hom) (N.map_preimage t)
    exact congrArg Quiver.Hom.unop h⟩
  have hess : S.EssSurj := ⟨fun z => by
    let e₀ : (B.obj ⋙ forget AddCommGrpCat).Elements :=
      (B.obj ⋙ forget AddCommGrpCat).elementsMk (op z.base) (pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
        ⟨op z.base⟩) from z.fiber).down)
    let y := (N.objPreimage e₀).unop
    let i : N.obj (op y) ≅ e₀ := N.objObjPreimageIso e₀
    have h1 : (B.obj ⋙ forget AddCommGrpCat).map i.hom.hom (s.1 (op y)) = pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
        ⟨op z.base⟩) from z.fiber).down :=
      i.hom.map_val
    have h2 : (B.obj ⋙ forget AddCommGrpCat).map i.inv.hom (pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
        ⟨op z.base⟩) from z.fiber).down) = s.1 (op y) :=
      i.inv.map_val
    obtain ⟨m, hm⟩ := exists_sectionTotal_hom B (z := z) (z' := S.obj y) i.hom.hom.unop
      (by rw [hu']; exact h1.symm)
    obtain ⟨m', hm'⟩ := exists_sectionTotal_hom B (z := S.obj y) (z' := z) i.inv.hom.unop
      (by rw [hu']; exact h2.symm)
    refine ⟨y, ⟨⟨m', m, sectionTotal_hom_ext B _ _ ?_, sectionTotal_hom_ext B _ _ ?_⟩⟩⟩
    · change m'.base ≫ m.base = 𝟙 _
      rw [hm, hm']
      exact congrArg (fun q => q.hom.unop) i.hom_inv_id
    · change m.base ≫ m'.base = 𝟙 _
      rw [hm, hm']
      exact congrArg (fun q => q.hom.unop) i.inv_hom_id⟩
  exact { }

end HodgeAtoms.Stack
