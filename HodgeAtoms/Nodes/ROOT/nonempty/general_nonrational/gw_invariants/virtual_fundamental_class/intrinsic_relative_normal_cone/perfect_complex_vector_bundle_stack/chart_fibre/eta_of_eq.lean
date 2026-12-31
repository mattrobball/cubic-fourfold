module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false in
/-- If a `Cat.{1,2}`-valued pseudofunctor `A` on the universe-lifted total category of `F`
equals the abelian quotient stack of a morphism `d : L ⟶ R` of abelian sheaves, then a strong
transformation into the double precomposition along a chart-point functor with target `A` can be
composed with the slice restriction of the abelian quotient stack, preserving pointwise
equivalence of components. -/
theorem chartFibreProduct_eta_of_eq
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    {W : Scheme.{0}}
    (QW : Pseudofunctor (LocallyDiscrete (Over W)ᵒᵖ) Cat.{0, 1})
    (YW : AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
    (θ : Over W ⥤ Over YW)
    (J : GrothendieckTopology (AsSmall.{1} (Pseudofunctor.CoGrothendieck F)))
    (L R : Sheaf J AddCommGrpCat.{1}) (d : L ⟶ R)
    (A : Pseudofunctor
      (LocallyDiscrete (AsSmall.{1} (Pseudofunctor.CoGrothendieck F))ᵒᵖ) Cat.{1, 2})
    (hA : A = abelianQuotientStack J L R d)
    (α : (QW.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2} ⟶
      θ.op.toPseudofunctor.comp ((Over.forget YW).op.toPseudofunctor.comp A))
    (hα : ∀ t : Over W, (α.app ⟨op t⟩).toFunctor.IsEquivalence) :
    ∃ η : (QW.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2} ⟶
        θ.op.toPseudofunctor.comp
          (abelianQuotientStack (J.over YW) (L.over YW) (R.over YW)
            ((J.overPullback AddCommGrpCat.{1} YW).map d)),
      ∀ t : Over W, (η.app ⟨op t⟩).toFunctor.IsEquivalence := by
  subst hA
  obtain ⟨ρ, hρ⟩ := abelianQuotientStack_sliceRestriction J L R d YW
  refine ⟨α ≫ θ.op.toPseudofunctor.whiskerLeft ρ, fun t => ?_⟩
  rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
  have h1 : (α.app ⟨op t⟩).toFunctor.IsEquivalence := hα t
  have h2 : ((θ.op.toPseudofunctor.whiskerLeft ρ).app ⟨op t⟩).toFunctor.IsEquivalence := by
    rw [Pseudofunctor.whiskerLeft_app]
    exact hρ (θ.op.toPseudofunctor.obj ⟨op t⟩)
  haveI := h1
  haveI := h2
  exact Functor.isEquivalence_trans _ _

end HodgeAtoms.Stack
