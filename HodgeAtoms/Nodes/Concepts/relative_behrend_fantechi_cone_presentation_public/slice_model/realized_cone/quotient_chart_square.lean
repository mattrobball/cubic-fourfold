module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.chart_square
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.section_functor
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.chart_square_total
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.section_total

/-!
# The chart of a quotient stack on another site

Let `W` be a stack over `X` whose total category is the one of a quotient stack `[B/A]`, with a chart
`V → W` given by a section of `B`. A functor from `[B/A]` to a quotient stack `[B'/A']` on another
site which carries points of torsors to points of torsors carries this chart to the trivial-torsor
chart of `[B'/A']`, and the base components of the resulting square are known.
-/

public section

universe w v u w' v' u'

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

set_option hygiene false in
local notation "SectionsOf(" B ")" =>
  ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} ((B).obj ⋙ CategoryTheory.forget AddCommGrpCat)).comp
    (catObjectULift.{max u v})).comp (catULift.{max u v})

set_option hygiene false in
local notation "SectionsOf'(" B ")" =>
  ((CategoryTheory.Pseudofunctor.ofPresheaf.{w' + 1} ((B).obj ⋙ CategoryTheory.forget AddCommGrpCat)).comp
    (catObjectULift.{max u' v'})).comp (catULift.{max u' v'})

/-- A family of maps applied to the same element over equal objects. -/
private theorem heq_apply_of_eq {X : Type*} {P Q : X → Type*} (c : ∀ x, P x → Q x) {a b : X}
    (h : a = b) {s : P a} {t : P b} (hst : HEq s t) : HEq (c a s) (c b t) := by
  subst h
  rw [eq_of_heq hst]

/-- Compatible maps from the sections of `B` to the sections of `B'` along `H` give a functor
between the categories of sections. -/
theorem exists_sectionFunctor_of_map {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {B : Sheaf J AddCommGrpCat.{w}} {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
    {B' : Sheaf J' AddCommGrpCat.{w'}} (H : C ⥤ C')
    (c : ∀ x : C, B.obj.obj (op x) → B'.obj.obj (op (H.obj x)))
    (hc : ∀ {x y : C} (f : x ⟶ y) (b : B.obj.obj (op y)),
      c x (B.obj.map f.op b) = B'.obj.map (H.map f).op (c y b)) :
    ∃ s : Pseudofunctor.CoGrothendieck SectionsOf(B) ⥤ Pseudofunctor.CoGrothendieck SectionsOf'(B'),
      s ⋙ Pseudofunctor.CoGrothendieck.forget _ = Pseudofunctor.CoGrothendieck.forget _ ⋙ H ∧
      ∀ z, HEq (pt (B'.obj ⋙ CategoryTheory.forget AddCommGrpCat) (T := (s.obj z).base)
        (show ULift.{max u' v'} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w' + 1}
          (B'.obj ⋙ CategoryTheory.forget AddCommGrpCat)).obj ⟨op (s.obj z).base⟩) from
            (s.obj z).fiber).down)
        (c z.base (pt (B.obj ⋙ CategoryTheory.forget AddCommGrpCat) (T := z.base)
          (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
            (B.obj ⋙ CategoryTheory.forget AddCommGrpCat)).obj ⟨op z.base⟩) from z.fiber).down)) :=
  exists_sectionFunctor B' (Pseudofunctor.CoGrothendieck.forget SectionsOf(B) ⋙ H) (fun z => c z.base
      (pt (B.obj ⋙ CategoryTheory.forget AddCommGrpCat) (T := z.base)
        (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
          (B.obj ⋙ CategoryTheory.forget AddCommGrpCat)).obj ⟨op z.base⟩) from z.fiber).down))
    (fun φ => (hc φ.base _).symm.trans (congrArg (c _) (sectionTotal_hom_eq B φ).symm))

universe z z' uC

/-- The chart `V → W` of a quotient stack `[B/A]` over `X`, seen through a stack `E` over `M` whose
total category is the one of a quotient stack `[B'/A']` on another site, is the trivial-torsor chart
of `[B'/A']`, with the pasted two-cell over `M` and the values of the section carried by `c`. -/
theorem exists_quotient_chart_square {C₀ : Type uC} [Category* C₀]
    {V W E M X : LocallyDiscrete C₀ᵒᵖ ⥤ᵖ Cat.{z, z'}} {q : V ⟶ W} {t : W ⟶ E} {p : E ⟶ M}
    {pW : W ⟶ X} {g : X ⟶ M} {π : V ⟶ X} (cell : t ≫ p ≅ pW ≫ g) (tri : q ≫ pW ≅ π)
    {C' : Type u'} [Category.{v'} C'] {bc : M.CoGrothendieck ⥤ C'}
    {J : GrothendieckTopology X.CoGrothendieck} {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {J' : GrothendieckTopology C'} {A' B' : Sheaf J' AddCommGrpCat.{w'}} {d' : A' ⟶ B'}
    {P : LocallyDiscrete C'ᵒᵖ ⥤ᵖ Cat}
    {m : E.CoGrothendieck ⥤ P.CoGrothendieck}
    {ε : W.CoGrothendieck ⥤ (abelianQuotientStack J A B d).CoGrothendieck}
    {Φ : (abelianQuotientStack J A B d).CoGrothendieck ⥤
      (abelianQuotientStack J' A' B' d').CoGrothendieck}
    {β : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅ Pseudofunctor.CoGrothendieck.forget _ ⋙ map g ⋙ bc}
    {c : ∀ x : X.CoGrothendieck, B.obj.obj (op x) → B'.obj.obj (op ((map g ⋙ bc).obj x))}
    (hc : ∀ {x y : X.CoGrothendieck} (f : x ⟶ y) (b : B.obj.obj (op y)),
      c x (B.obj.map f.op b) = B'.obj.map ((map g ⋙ bc).map f).op (c y b))
    (hΦ : PreservesQuotientPoints Φ β c)
    {γ : abelianQuotientStack J' A' B' d' ⟶ P}
    (χ : ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
      (B.obj ⋙ CategoryTheory.forget AddCommGrpCat)).comp (catObjectULift)).comp (catULift) ⟶
        abelianQuotientStack J A B d)
    (T : TrivialTorsorChartData J A B d χ)
    (χ' : SectionsOf'(B') ⟶ abelianQuotientStack J' A' B' d')
    (T' : TrivialTorsorChartData J' A' B' d' χ')
    (s : V.CoGrothendieck ⥤ Pseudofunctor.CoGrothendieck
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
        (B.obj ⋙ CategoryTheory.forget AddCommGrpCat)).comp (catObjectULift)).comp (catULift)))
    (τ : map t ⋙ m ≅ ε ⋙ Φ ⋙ map γ) (comm : map q ⋙ ε ≅ s ⋙ map χ)
    (hs : s ⋙ Pseudofunctor.CoGrothendieck.forget _ = map π) (hε : ε ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅ map pW)
    (hcomm : ∀ y, (Pseudofunctor.CoGrothendieck.forget _).map (comm.hom.app y) ≫ eqToHom (Functor.congr_obj hs y) =
      hε.hom.app ((map q).obj y) ≫ (totalModificationComponent tri y).hom)
    (hm : m ⋙ Pseudofunctor.CoGrothendieck.forget P ≅ map p ⋙ bc)
    (hτ : ∀ a, (τ.hom.app a).base ≫ β.hom.app (ε.obj a) ≫ (map g ⋙ bc).map (hε.hom.app a) =
      hm.hom.app ((map t).obj a) ≫ bc.map (totalModificationComponent cell a).hom)
    (val : ∀ y : V.CoGrothendieck, B.obj.obj (op ((map π).obj y)))
    (hval : ∀ y, HEq (pt (B.obj ⋙ CategoryTheory.forget AddCommGrpCat) (T := (s.obj y).base)
      (show ULift ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
        (B.obj ⋙ CategoryTheory.forget AddCommGrpCat)).obj ⟨op (s.obj y).base⟩) from
          (s.obj y).fiber).down) (val y)) :
    ∃ (hOver : (q ≫ t) ≫ p ≅ π ≫ g)
      (s' : V.CoGrothendieck ⥤ Pseudofunctor.CoGrothendieck SectionsOf'(B'))
      (hSource : s' ⋙ Pseudofunctor.CoGrothendieck.forget _ = map (π ≫ g) ⋙ bc)
      (square : map (q ≫ t) ⋙ m ≅ s' ⋙ map χ' ⋙ map γ),
      (∀ y, HEq (pt (B'.obj ⋙ CategoryTheory.forget AddCommGrpCat) (T := (s'.obj y).base)
        (show ULift.{max u' v'} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w' + 1}
          (B'.obj ⋙ CategoryTheory.forget AddCommGrpCat)).obj ⟨op (s'.obj y).base⟩) from
            (s'.obj y).fiber).down) (c ((map π).obj y) (val y))) ∧
      ∀ y, (square.hom.app y).base ≫ eqToHom (Functor.congr_obj hSource y) =
        hm.hom.app ((map (q ≫ t)).obj y) ≫ bc.map (totalModificationComponent hOver y).hom := by
  obtain ⟨s₁, hs₁, hv⟩ := exists_sectionFunctor_of_map (B := B) (B' := B') (map g ⋙ bc) c hc
  obtain ⟨κ, hκ⟩ := exists_chart_square hΦ χ T χ' T' s₁ hs₁ hv
  obtain ⟨hOver, hSource, square, h⟩ := exists_chart_total_square cell tri τ comm κ β hs₁ hκ hs hε
    hcomm hm hτ
  exact ⟨hOver, s ⋙ s₁, hSource, square, fun y => (hv (s.obj y)).trans
    (heq_apply_of_eq c (Functor.congr_obj hs y) (hval y)), h⟩

end HodgeAtoms.Stack
