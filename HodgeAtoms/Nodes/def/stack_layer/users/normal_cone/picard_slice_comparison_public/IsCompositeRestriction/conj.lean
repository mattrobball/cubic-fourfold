module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp_four_conj

public section

set_option linter.style.haveILetI false

open CategoryTheory MonoidalCategory

namespace HodgeAtoms.Stack.PicardStackDiagram

variable {B B' B'' : Type*} [Category* B] [Category* B'] [Category* B'']
  (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B}
  {Q : PicardStackDiagram B'} {R S : PicardStackDiagram B''}
  {hP : P.Transition} {hQ : Q.Transition} {hR : R.Transition} {hS : S.Transition}

/-- The component of the successive composite (comparison, reindexed first morphism, second
morphism, change of complex) at `X` is the composite of the components of the last three, once
these are identified with functors. -/
theorem reindexCompComparison_comp_three_app
    (first : (P.reindex k).Hom Q (reindexTransition k hP) hQ)
    (second : (Q.reindex l).Hom R (reindexTransition l hQ) hR)
    (changeComplex : R.Hom S hR hS) (X : LocallyDiscrete B'')
    {F₁ : ((P.reindex k).reindex l).diagram.obj X ⥤ (Q.reindex l).diagram.obj X}
    {F₂ : (Q.reindex l).diagram.obj X ⥤ R.diagram.obj X}
    {F₃ : R.diagram.obj X ⥤ S.diagram.obj X}
    (h₁ : (first.reindex l).toStrongTrans.app X = F₁.toCatHom)
    (h₂ : second.toStrongTrans.app X = F₂.toCatHom)
    (h₃ : changeComplex.toStrongTrans.app X = F₃.toCatHom) :
    ((((reindexCompComparison k l).comp (first.reindex l)).comp second).comp
      changeComplex).toStrongTrans.app X = (F₁ ⋙ F₂ ⋙ F₃).toCatHom := by
  calc _ = ((𝟙 _ ≫ F₁.toCatHom) ≫ F₂.toCatHom) ≫ F₃.toCatHom :=
        congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·)
          (reindexCompComparison_app k l (P := P) (hP := hP) X) h₁) h₂) h₃
    _ = _ := rfl

/-- The component at `X` of a comparison between the successive composite and a direct
morphism, written as `θ : F₁ ⋙ F₂ ⋙ F₃ ≅ G` conjugated by the identifications of the
components with functors, is monoidal for the morphisms' own braided structures, provided `θ`
is monoidal for all braided structures on the four functors heterogeneously equal to the
morphisms' own. -/
theorem isMonoidal_reindexCompComparison_comp_three_conj
    (first : (P.reindex k).Hom Q (reindexTransition k hP) hQ)
    (second : (Q.reindex l).Hom R (reindexTransition l hQ) hR)
    (changeComplex : R.Hom S hR hS)
    (direct : (P.reindex (l ⋙ k)).Hom S (reindexTransition (l ⋙ k) hP) hS)
    (X : LocallyDiscrete B'')
    (F₁ : ((P.reindex k).reindex l).diagram.obj X ⥤ (Q.reindex l).diagram.obj X)
    (F₂ : (Q.reindex l).diagram.obj X ⥤ R.diagram.obj X)
    (F₃ : R.diagram.obj X ⥤ S.diagram.obj X)
    (G : ((P.reindex k).reindex l).diagram.obj X ⥤ S.diagram.obj X)
    (h₁ : (first.reindex l).toStrongTrans.app X = F₁.toCatHom)
    (h₂ : second.toStrongTrans.app X = F₂.toCatHom)
    (h₃ : changeComplex.toStrongTrans.app X = F₃.toCatHom)
    (hG : direct.toStrongTrans.app X = G.toCatHom)
    (hF : ((((reindexCompComparison k l).comp (first.reindex l)).comp second).comp
      changeComplex).toStrongTrans.app X = (F₁ ⋙ F₂ ⋙ F₃).toCatHom)
    (θ : F₁ ⋙ F₂ ⋙ F₃ ≅ G)
    (hθ : letI := ((P.reindex k).reindex l).monoidal X; letI := (Q.reindex l).monoidal X
      letI := R.monoidal X; letI := S.monoidal X
      letI := ((P.reindex k).reindex l).symmetric X; letI := (Q.reindex l).symmetric X
      letI := R.symmetric X; letI := S.symmetric X
      ∀ (j₁ : F₁.Braided), HEq ((first.reindex l).braided X) j₁ →
      ∀ (j₂ : F₂.Braided), HEq (second.braided X) j₂ →
      ∀ (j₃ : F₃.Braided), HEq (changeComplex.braided X) j₃ →
      ∀ (jG : G.Braided), HEq (direct.braided X) jG →
        letI : F₁.LaxMonoidal := j₁.toMonoidal.toLaxMonoidal
        letI : F₂.LaxMonoidal := j₂.toMonoidal.toLaxMonoidal
        letI : F₃.LaxMonoidal := j₃.toMonoidal.toLaxMonoidal
        letI : G.LaxMonoidal := jG.toMonoidal.toLaxMonoidal
        NatTrans.IsMonoidal θ.hom) :
    letI := (P.reindex (l ⋙ k)).monoidal X; letI := S.monoidal X
    letI := (P.reindex (l ⋙ k)).symmetric X; letI := S.symmetric X
    letI := ((((reindexCompComparison k l).comp (first.reindex l)).comp second).comp
      changeComplex).braided X
    letI := direct.braided X
    NatTrans.IsMonoidal (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom hG.symm).toNatTrans := by
  refine PicardStackMorphism.isMonoidal_comp_four_conj (reindexCompComparison k l)
    (first.reindex l) second changeComplex direct X (𝟭 _) F₁ F₂ F₃ G
    (reindexCompComparison_app k l X) h₁ h₂ h₃ hG hF θ ?_
  intro j₀ j₁ j₂ j₃ jG e₀ e₁ e₂ e₃ eG
  obtain rfl := eq_of_heq (e₀.symm.trans (reindexCompComparison_braided k l X))
  exact isMonoidal_id_comp _ (hθ j₁ e₁ j₂ e₂ j₃ e₃ jG eG)

end HodgeAtoms.Stack.PicardStackDiagram
