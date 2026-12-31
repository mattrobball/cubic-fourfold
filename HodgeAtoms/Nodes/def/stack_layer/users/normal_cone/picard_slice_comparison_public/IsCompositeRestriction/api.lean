module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws

public section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

theorem isCompositeRestriction_def {B B' B'' : Type*} [Category* B] [Category* B'] [Category* B'']
    (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B}
    {Q : PicardStackDiagram B'} {R S : PicardStackDiagram B''}
    {hP : P.Transition} {hQ : Q.Transition} {hR : R.Transition} {hS : S.Transition}
    (first : (P.reindex k).Hom Q (reindexTransition k hP) hQ)
    (second : (Q.reindex l).Hom R (reindexTransition l hQ) hR)
    (changeComplex : R.Hom S hR hS)
    (direct : (P.reindex (l ⋙ k)).Hom S (reindexTransition (l ⋙ k) hP) hS) :
    IsCompositeRestriction k l first second changeComplex direct =
      ((((reindexCompComparison k l).comp (first.reindex l)).comp second).comp
        changeComplex).IsIsomorphic direct := by
  rfl


end HodgeAtoms.Stack.PicardStackDiagram

namespace HodgeAtoms.Stack.PicardStackMorphism

universe u v u' v'

variable {B : Type u} [Category.{v} B]
variable {P₀ P₁ P₂ P₃ P₄ P₅ : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
variable {M₀ : ∀ X, MonoidalCategory (P₀.obj X)}
  {M₁ : ∀ X, MonoidalCategory (P₁.obj X)}
  {M₂ : ∀ X, MonoidalCategory (P₂.obj X)}
  {M₃ : ∀ X, MonoidalCategory (P₃.obj X)}
  {M₄ : ∀ X, MonoidalCategory (P₄.obj X)}
  {M₅ : ∀ X, MonoidalCategory (P₅.obj X)}
  {S₀ : ∀ X, letI := M₀ X; SymmetricCategory (P₀.obj X)}
  {S₁ : ∀ X, letI := M₁ X; SymmetricCategory (P₁.obj X)}
  {S₂ : ∀ X, letI := M₂ X; SymmetricCategory (P₂.obj X)}
  {S₃ : ∀ X, letI := M₃ X; SymmetricCategory (P₃.obj X)}
  {S₄ : ∀ X, letI := M₄ X; SymmetricCategory (P₄.obj X)}
  {S₅ : ∀ X, letI := M₅ X; SymmetricCategory (P₅.obj X)}
  {R₀ : ∀ {X Y} (f : X ⟶ Y), letI := M₀ X; letI := M₀ Y; (P₀.map f).toFunctor.Monoidal}
  {R₁ : ∀ {X Y} (f : X ⟶ Y), letI := M₁ X; letI := M₁ Y; (P₁.map f).toFunctor.Monoidal}
  {R₂ : ∀ {X Y} (f : X ⟶ Y), letI := M₂ X; letI := M₂ Y; (P₂.map f).toFunctor.Monoidal}
  {R₃ : ∀ {X Y} (f : X ⟶ Y), letI := M₃ X; letI := M₃ Y; (P₃.map f).toFunctor.Monoidal}
  {R₄ : ∀ {X Y} (f : X ⟶ Y), letI := M₄ X; letI := M₄ Y; (P₄.map f).toFunctor.Monoidal}
  {R₅ : ∀ {X Y} (f : X ⟶ Y), letI := M₅ X; letI := M₅ Y; (P₅.map f).toFunctor.Monoidal}

/-- Regrouping five composable additive morphisms: `a` composed with
`((b.comp c).comp d)` reassociates to the left-associated composite. -/
theorem comp_regroup_left (a : PicardStackMorphism P₀ P₁ M₀ M₁ S₀ S₁ R₀ R₁)
    (b : PicardStackMorphism P₁ P₂ M₁ M₂ S₁ S₂ R₁ R₂)
    (c : PicardStackMorphism P₂ P₃ M₂ M₃ S₂ S₃ R₂ R₃)
    (d : PicardStackMorphism P₃ P₄ M₃ M₄ S₃ S₄ R₃ R₄)
    (e : PicardStackMorphism P₄ P₅ M₄ M₅ S₄ S₅ R₄ R₅) :
    ((a.comp ((b.comp c).comp d)).comp e).IsIsomorphic
      ((((a.comp b).comp c).comp d).comp e) :=
  (((comp_assoc_isIsomorphic a (b.comp c) d).symm.comp (IsIsomorphic.refl e)).trans
    (((comp_assoc_isIsomorphic a b c).symm.comp (IsIsomorphic.refl d)).comp
      (IsIsomorphic.refl e)))

end HodgeAtoms.Stack.PicardStackMorphism

namespace HodgeAtoms.Stack.PicardStackDiagram

/-- First regrouping step for `IsCompositeRestriction.of_comp_squares`: reindexing
`first.comp b` and reassociating to `(b.reindex l).comp second'` in the middle. -/
theorem IsCompositeRestriction.of_comp_squares_reindex_step {B B' B'' : Type*} [Category* B] [Category* B']
    [Category* B''] (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B}
    {Q Q' : PicardStackDiagram B'} {R' R'' S : PicardStackDiagram B''}
    {hP : P.Transition} {hQ : Q.Transition} {hQ' : Q'.Transition}
    {hR' : R'.Transition} {hR'' : R''.Transition}
    {hS : S.Transition}
    (first : (P.reindex k).Hom Q (reindexTransition k hP) hQ)
    (b : Q.Hom Q' hQ hQ')
    (second' : (Q'.reindex l).Hom R' (reindexTransition l hQ') hR')
    (i : R'.Hom R'' hR' hR'')
    (t : R''.Hom S hR'' hS) :
    (((((reindexCompComparison k l).comp ((first.comp b).reindex l)).comp (second'.comp i)).comp t)).IsIsomorphic (((reindexCompComparison k l).comp (((first.reindex l).comp ((b.reindex l).comp second')).comp i)).comp t) := by
  open PicardStackMorphism in
  have step1 : (((((reindexCompComparison k l).comp ((first.comp b).reindex l)).comp (second'.comp i)).comp t)).IsIsomorphic ((((reindexCompComparison k l).comp ((first.reindex l).comp (b.reindex l))).comp (second'.comp i)).comp t) :=
    ((((IsIsomorphic.refl _).comp (PicardStackMorphism.reindex_comp_isIsomorphic l first b)).comp (IsIsomorphic.refl _)).comp (IsIsomorphic.refl _))
  have s2a : (((((reindexCompComparison k l).comp ((first.reindex l).comp (b.reindex l))).comp (second'.comp i)).comp t)).IsIsomorphic (((reindexCompComparison k l).comp (((first.reindex l).comp (b.reindex l)).comp (second'.comp i))).comp t) :=
    ((PicardStackMorphism.comp_assoc_isIsomorphic _ _ _).comp (IsIsomorphic.refl _))
  have s2b : ((((reindexCompComparison k l).comp (((first.reindex l).comp (b.reindex l)).comp (second'.comp i))).comp t)).IsIsomorphic (((reindexCompComparison k l).comp (((first.reindex l).comp ((b.reindex l).comp second')).comp i)).comp t) :=
    (((IsIsomorphic.refl _).comp (((PicardStackMorphism.comp_assoc_isIsomorphic ((first.reindex l).comp (b.reindex l)) second' i)).symm.trans ((PicardStackMorphism.comp_assoc_isIsomorphic (first.reindex l) (b.reindex l) second').comp (IsIsomorphic.refl _)))).comp (IsIsomorphic.refl _))
  exact step1.trans (s2a.trans s2b)

/-- Second regrouping step for `IsCompositeRestriction.of_comp_squares`: reassociating
the middle `(b.reindex l).comp second'` to the front. -/
theorem IsCompositeRestriction.of_comp_squares_regroup_step {B B' B'' : Type*} [Category* B] [Category* B']
    [Category* B''] (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B}
    {Q Q' : PicardStackDiagram B'} {R R' R'' S S' : PicardStackDiagram B''}
    {hP : P.Transition} {hQ : Q.Transition} {hQ' : Q'.Transition}
    {hR : R.Transition} {hR' : R'.Transition} {hR'' : R''.Transition}
    {hS : S.Transition} {hS' : S'.Transition}
    (first : (P.reindex k).Hom Q (reindexTransition k hP) hQ)
    (_second : (Q.reindex l).Hom R (reindexTransition l hQ) hR)
    (_changeComplex : R.Hom S hR hS)
    (_direct : (P.reindex (l ⋙ k)).Hom S (reindexTransition (l ⋙ k) hP) hS)
    (b : Q.Hom Q' hQ hQ')
    (s : R.Hom R' hR hR')
    (second' : (Q'.reindex l).Hom R' (reindexTransition l hQ') hR')
    (i : R'.Hom R'' hR' hR'')
    (t : R''.Hom S' hR'' hS') :
    ((((reindexCompComparison k l).comp (((first.reindex l).comp ((b.reindex l).comp second')).comp i)).comp t)).IsIsomorphic (((((reindexCompComparison k l).comp (first.reindex l)).comp ((b.reindex l).comp second')).comp i).comp t) := by
  exact PicardStackMorphism.comp_regroup_left _ _ _ _ _

/-- Middle pasting step for `IsCompositeRestriction.of_comp_squares`: moving
`(b.reindex l).comp second'` to `second.comp s` and regrouping to
`((s.comp i).comp t)` at the end. -/
theorem IsCompositeRestriction.of_comp_squares_middle_paste {B B' B'' : Type*} [Category* B] [Category* B']
    [Category* B''] (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B}
    {Q Q' : PicardStackDiagram B'} {R R' R'' S : PicardStackDiagram B''}
    {hP : P.Transition} {hQ : Q.Transition} {hQ' : Q'.Transition}
    {hR : R.Transition} {hR' : R'.Transition} {hR'' : R''.Transition}
    {hS : S.Transition}
    (first : (P.reindex k).Hom Q (reindexTransition k hP) hQ)
    (second : (Q.reindex l).Hom R (reindexTransition l hQ) hR)
    (b : Q.Hom Q' hQ hQ')
    (s : R.Hom R' hR hR')
    (second' : (Q'.reindex l).Hom R' (reindexTransition l hQ') hR')
    (i : R'.Hom R'' hR' hR'')
    (t : R''.Hom S hR'' hS)
    (h1 : ((b.reindex l).comp second').IsIsomorphic (second.comp s)) :
    ((((((reindexCompComparison k l).comp (first.reindex l)).comp ((b.reindex l).comp second')).comp i).comp t)).IsIsomorphic ((((reindexCompComparison k l).comp (first.reindex l)).comp second).comp ((s.comp i).comp t)) := by
  open PicardStackMorphism in
  have step3 : ((((((reindexCompComparison k l).comp (first.reindex l)).comp ((b.reindex l).comp second')).comp i).comp t)).IsIsomorphic (((((reindexCompComparison k l).comp (first.reindex l)).comp (second.comp s)).comp i).comp t) :=
    ((((IsIsomorphic.refl _).comp h1).comp (IsIsomorphic.refl _)).comp (IsIsomorphic.refl _))
  have s4a : ((((((reindexCompComparison k l).comp (first.reindex l)).comp (second.comp s)).comp i).comp t)).IsIsomorphic ((((reindexCompComparison k l).comp (first.reindex l)).comp (second.comp s)).comp (i.comp t)) :=
    (PicardStackMorphism.comp_assoc_isIsomorphic _ _ _)
  have s4b : (((((reindexCompComparison k l).comp (first.reindex l)).comp (second.comp s)).comp (i.comp t))).IsIsomorphic (((reindexCompComparison k l).comp (first.reindex l)).comp ((second.comp s).comp (i.comp t))) :=
    (PicardStackMorphism.comp_assoc_isIsomorphic _ _ _)
  have s4c : ((((reindexCompComparison k l).comp (first.reindex l)).comp ((second.comp s).comp (i.comp t)))).IsIsomorphic (((reindexCompComparison k l).comp (first.reindex l)).comp (second.comp (s.comp (i.comp t)))) :=
    ((IsIsomorphic.refl _).comp (PicardStackMorphism.comp_assoc_isIsomorphic _ _ _))
  have s4d : ((((reindexCompComparison k l).comp (first.reindex l)).comp (second.comp (s.comp (i.comp t))))).IsIsomorphic (((reindexCompComparison k l).comp (first.reindex l)).comp (second.comp ((s.comp i).comp t))) :=
    ((IsIsomorphic.refl _).comp ((IsIsomorphic.refl _).comp ((PicardStackMorphism.comp_assoc_isIsomorphic _ _ _)).symm))
  have s4e : ((((reindexCompComparison k l).comp (first.reindex l)).comp (second.comp ((s.comp i).comp t)))).IsIsomorphic ((((reindexCompComparison k l).comp (first.reindex l)).comp second).comp ((s.comp i).comp t)) :=
    ((PicardStackMorphism.comp_assoc_isIsomorphic _ _ _)).symm
  exact step3.trans ((((s4a.trans s4b).trans s4c).trans s4d).trans s4e)

/-- Formal pasting for composite restrictions: given the composite law for
`first`, `second`, `changeComplex` and `direct`, a square moving `b` past
`second'` to `s` after `second`, and a square moving `(s.comp i).comp t` to
`j` after `changeComplex`, the composite law holds for `first.comp b`,
`second'.comp i`, `t` and `direct.comp j`. The initial
`reindexCompComparison` is left fixed. -/
theorem IsCompositeRestriction.of_comp_squares {B B' B'' : Type*} [Category* B] [Category* B']
    [Category* B''] (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B}
    {Q Q' : PicardStackDiagram B'} {R R' R'' S S' : PicardStackDiagram B''}
    {hP : P.Transition} {hQ : Q.Transition} {hQ' : Q'.Transition}
    {hR : R.Transition} {hR' : R'.Transition} {hR'' : R''.Transition}
    {hS : S.Transition} {hS' : S'.Transition}
    (first : (P.reindex k).Hom Q (reindexTransition k hP) hQ)
    (second : (Q.reindex l).Hom R (reindexTransition l hQ) hR)
    (changeComplex : R.Hom S hR hS)
    (direct : (P.reindex (l ⋙ k)).Hom S (reindexTransition (l ⋙ k) hP) hS)
    (b : Q.Hom Q' hQ hQ')
    (s : R.Hom R' hR hR')
    (second' : (Q'.reindex l).Hom R' (reindexTransition l hQ') hR')
    (i : R'.Hom R'' hR' hR'')
    (t : R''.Hom S' hR'' hS')
    (j : S.Hom S' hS hS')
    (h : IsCompositeRestriction k l first second changeComplex direct)
    (h1 : ((b.reindex l).comp second').IsIsomorphic (second.comp s))
    (h2 : ((s.comp i).comp t).IsIsomorphic (changeComplex.comp j))  :
    IsCompositeRestriction k l (first.comp b) (second'.comp i) t (direct.comp j) := by
  rw [isCompositeRestriction_def] at h ⊢
  open PicardStackMorphism in
  have step5 : (((((reindexCompComparison k l).comp (first.reindex l)).comp second).comp ((s.comp i).comp t))).IsIsomorphic ((((reindexCompComparison k l).comp (first.reindex l)).comp second).comp (changeComplex.comp j)) :=
    ((IsIsomorphic.refl _).comp h2)
  have step6 : (((((reindexCompComparison k l).comp (first.reindex l)).comp second).comp (changeComplex.comp j))).IsIsomorphic (direct.comp j) :=
    (((PicardStackMorphism.comp_assoc_isIsomorphic _ _ _)).symm.trans (h.comp (IsIsomorphic.refl _)))
  exact (((IsCompositeRestriction.of_comp_squares_reindex_step k l first b second' i t).trans (IsCompositeRestriction.of_comp_squares_regroup_step k l first second changeComplex direct b s second' i t)).trans (IsCompositeRestriction.of_comp_squares_middle_paste k l first second b s second' i t h1)).trans (step5.trans step6)

end HodgeAtoms.Stack.PicardStackDiagram
