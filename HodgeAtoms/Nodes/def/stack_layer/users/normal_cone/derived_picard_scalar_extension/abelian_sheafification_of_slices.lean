module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.LeftExact
import StacksFrontier.CategoryTheory.Sites.Sheafification.SheafificationFromSlices
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_type_sheafification

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- Slice sheafification for sets gives left exact sheafification for abelian presheaves
on the original site, with the same locally bijective criterion. -/
@[blueprint "abelian_sheafification_of_slices"]
theorem abelianSheafification_of_slices
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    HasSheafify J AddCommGrpCat.{w} ∧ J.WEqualsLocallyBijective AddCommGrpCat.{w} := by
  haveI : ∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w} :=
    fun U => (abelianSheafification_of_typeSheafification (J.over U)).1
  haveI : ∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w} :=
    fun U => (abelianSheafification_of_typeSheafification (J.over U)).2
  -- A sheaf of abelian groups all of whose values are universe lifts is itself the lift of
  -- a sheaf.
  have essImage_aux : ∀ (Q : Sheaf J AddCommGrpCat.{max u v w}),
      (∀ X, AddCommGrpCat.uliftFunctor.{max u v, w}.essImage (Q.obj.obj X)) →
      (sheafCompose J AddCommGrpCat.uliftFunctor.{max u v, w}).essImage Q := by
    intro Q hQ
    let U := AddCommGrpCat.uliftFunctor.{max u v, w}
    let P := Functor.essImage.liftFunctor Q.obj U hQ
    let e : P ⋙ U ≅ Q.obj := Functor.essImage.liftFunctorCompIso Q.obj U hQ
    exact ⟨⟨P, Presheaf.isSheaf_of_isSheaf_comp J P U
      ((Presheaf.isSheaf_of_iso_iff e).2 Q.property)⟩, ⟨ObjectProperty.isoMk _ e⟩⟩
  -- The large sheafification of a universe lift is again a universe lift, checked on slices.
  have essImage_sheafify_aux :
      ∀ [HasSheafify J AddCommGrpCat.{max u v w}] (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}),
      (sheafCompose J AddCommGrpCat.uliftFunctor.{max u v, w}).essImage
        ((presheafToSheaf J AddCommGrpCat.{max u v w}).obj
          (P ⋙ AddCommGrpCat.uliftFunctor.{max u v, w})) := by
    intro _ P
    have : J.WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
      Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{max u v w} J
    let U := AddCommGrpCat.uliftFunctor.{max u v, w}
    let Q := (presheafToSheaf J AddCommGrpCat.{max u v w}).obj (P ⋙ U)
    apply essImage_aux Q
    intro X
    have : (J.over X.unop).WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
      Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{max u v w}
        (J.over X.unop)
    let P₀ := (Over.forget X.unop).op ⋙ P
    let Q₀ := (presheafToSheaf (J.over X.unop) AddCommGrpCat.{w}).obj P₀
    let a := Functor.whiskerLeft (Over.forget X.unop).op
      (_root_.CategoryTheory.toSheafify J (P ⋙ U))
    let b := Functor.whiskerRight (_root_.CategoryTheory.toSheafify (J.over X.unop) P₀) U
    have ha : (J.over X.unop).W a := by
      have : Presheaf.IsLocallyInjective (J.over X.unop) a :=
        Presheaf.isLocallyInjective_whisker (J.over X.unop) J (Over.forget X.unop) _
      have : Presheaf.IsLocallySurjective (J.over X.unop) a :=
        Presheaf.isLocallySurjective_whisker (J.over X.unop) J (Over.forget X.unop) _
      exact (J.over X.unop).W_of_isLocallyBijective a
    have hb : (J.over X.unop).W b := by
      have : Presheaf.IsLocallyInjective (J.over X.unop) b :=
        Stacks.CategoryTheory.Presheaf.isLocallyInjective_whiskerRight_uliftFunctor (J.over X.unop)
          (_root_.CategoryTheory.toSheafify (J.over X.unop) P₀)
      have : Presheaf.IsLocallySurjective (J.over X.unop) b :=
        Stacks.CategoryTheory.Presheaf.isLocallySurjective_whiskerRight_uliftFunctor (J.over X.unop)
          (_root_.CategoryTheory.toSheafify (J.over X.unop) P₀)
      exact (J.over X.unop).W_of_isLocallyBijective b
    let e := Stacks.CategoryTheory.ObjectProperty.isoOfLocalMaps (Presheaf.IsSheaf (J.over X.unop)) a b ha hb
      (Q.over X.unop).property ((sheafCompose (J.over X.unop) U).obj Q₀).property
    exact ⟨Q₀.obj.obj (op (Over.mk (𝟙 X.unop))), ⟨(e.app (op (Over.mk (𝟙 X.unop)))).symm⟩⟩
  refine ⟨?_, Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_of_over J⟩
  have : HasSheafify J AddCommGrpCat.{max u v w} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w} J
  let U := AddCommGrpCat.uliftFunctor.{max u v, w}
  let iP := (Functor.whiskeringRight Cᵒᵖ _ _).obj U
  let iS := sheafCompose J U
  let G := iP ⋙ presheafToSheaf J AddCommGrpCat.{max u v w}
  have h (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : iS.essImage (G.obj P) := essImage_sheafify_aux P
  let e : G ≅ Functor.essImage.liftFunctor G iS h ⋙ iS :=
    (Functor.essImage.liftFunctorCompIso G iS h).symm
  let adj := (sheafificationAdjunction J AddCommGrpCat.{max u v w}).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful iP)
    (Functor.FullyFaithful.ofFullyFaithful iS) e (Iso.refl _)
  haveI : PreservesFiniteLimits (Functor.essImage.liftFunctor G iS h ⋙ iS) :=
    preservesFiniteLimits_of_natIso e
  haveI : PreservesFiniteLimits (Functor.essImage.liftFunctor G iS h) :=
    preservesFiniteLimits_of_reflects_of_preserves _ iS
  exact HasSheafify.mk' J AddCommGrpCat.{w} adj

end HodgeAtoms.Stack
