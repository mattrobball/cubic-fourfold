module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.CategoryTheory.Sites.Sheafification.SheafificationFromSlices
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.type_sheafification_of_slices_wEqualsLocallyBijective

@[expose] public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

private lemma hasSheafify_type_large'
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) :
    HasSheafify J (Type (max u v w)) := by
  have : ∀ X : C, Small.{max u v w, max u v} (J.Cover X)ᵒᵖ := fun _ => inferInstance
  infer_instance

private lemma wEqualsLocallyBijective_type_large'
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J (Type (max u v w))] :
    J.WEqualsLocallyBijective (Type (max u v w)) := by
  have : ∀ P : Cᵒᵖ ⥤ Type (max u v w),
      Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P) := fun P => by
    have := Stacks.CategoryTheory.GrothendieckTopology.isLocallyInjective_toSheafify_type_of_univLE J P
    rw [← toSheafify_plusPlusIsoSheafify_hom J (Type (max u v w)) P]
    infer_instance
  have : ∀ P : Cᵒᵖ ⥤ Type (max u v w),
      Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P) := fun P => by
    have := Stacks.CategoryTheory.GrothendieckTopology.isLocallySurjective_toSheafify_type_of_univLE J P
    rw [← toSheafify_plusPlusIsoSheafify_hom J (Type (max u v w)) P]
    infer_instance
  exact GrothendieckTopology.WEqualsLocallyBijective.mk' (J := J) (A := Type (max u v w))

private lemma hasWeakSheafify_type_of_over_local
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    HasWeakSheafify J (Type w) := by
  have : HasSheafify J (Type (max u v w)) := hasSheafify_type_large' J
  have : J.WEqualsLocallyBijective (Type (max u v w)) := wEqualsLocallyBijective_type_large' J
  let U := uliftFunctor.{max u v, w}
  let iP := (Functor.whiskeringRight Cᵒᵖ _ _).obj U
  let iS := sheafCompose J U
  let G := iP ⋙ presheafToSheaf J (Type (max u v w))
  have h (P : Cᵒᵖ ⥤ Type w) : iS.essImage (G.obj P) := by
    let Q := G.obj P
    have hX : ∀ X, U.essImage (Q.obj.obj X) := fun X => by
      have : HasSheafify (J.over X.unop) (Type (max u v w)) :=
        hasSheafify_type_large' (J.over X.unop)
      have : (J.over X.unop).WEqualsLocallyBijective (Type (max u v w)) :=
        wEqualsLocallyBijective_type_large' (J.over X.unop)
      let P₀ := (Over.forget X.unop).op ⋙ P
      let Q₀ := (presheafToSheaf (J.over X.unop) (Type w)).obj P₀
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
        have hbi : Presheaf.IsLocallyInjective (J.over X.unop)
            (_root_.CategoryTheory.toSheafify (J.over X.unop) P₀) := inferInstance
        have hbs : Presheaf.IsLocallySurjective (J.over X.unop)
            (_root_.CategoryTheory.toSheafify (J.over X.unop) P₀) := inferInstance
        have : Presheaf.IsLocallyInjective (J.over X.unop) b :=
          ⟨fun {Y} x y hxy =>
            (J.over X.unop).superset_covering (fun _ _ hg => congrArg ULift.up hg)
              (hbi.equalizerSieve_mem x.down y.down (congrArg ULift.down hxy))⟩
        have : Presheaf.IsLocallySurjective (J.over X.unop) b := by
          refine ⟨fun {Y} x => (J.over X.unop).superset_covering ?_ (hbs.imageSieve_mem x.down)⟩
          rintro _ _ ⟨y, hy⟩
          exact ⟨ULift.up y, congrArg ULift.up hy⟩
        exact (J.over X.unop).W_of_isLocallyBijective b
      let e := Stacks.CategoryTheory.ObjectProperty.isoOfLocalMaps (Presheaf.IsSheaf (J.over X.unop)) a b ha hb
        (Q.over X.unop).property ((sheafCompose (J.over X.unop) U).obj Q₀).property
      exact ⟨Q₀.obj.obj (op (Over.mk (𝟙 X.unop))), ⟨(e.app (op (Over.mk (𝟙 X.unop)))).symm⟩⟩
    let P' := Functor.essImage.liftFunctor Q.obj U hX
    let e' : P' ⋙ U ≅ Q.obj := Functor.essImage.liftFunctorCompIso Q.obj U hX
    exact ⟨⟨P', Presheaf.isSheaf_of_isSheaf_comp J P' U
      ((Presheaf.isSheaf_of_iso_iff e').2 Q.property)⟩, ⟨ObjectProperty.isoMk _ e'⟩⟩
  let e : G ≅ Functor.essImage.liftFunctor G iS h ⋙ iS :=
    (Functor.essImage.liftFunctorCompIso G iS h).symm
  exact ((sheafificationAdjunction J (Type (max u v w))).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful iP)
    (Functor.FullyFaithful.ofFullyFaithful iS) e (Iso.refl _)).isRightAdjoint

/-- Sheafification of presheaves of sets on every slice gives sheafification of presheaves of
sets on the site, inverting exactly the locally bijective maps. -/
@[blueprint "type_sheafification_of_slices"]
theorem typeSheafification_of_slices
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    HasWeakSheafify J (Type w) ∧ J.WEqualsLocallyBijective (Type w) := by
  have hSheafify : HasWeakSheafify J (Type w) :=
    hasWeakSheafify_type_of_over_local J
  have : HasWeakSheafify J (Type w) := hSheafify
  have hLocallyBijective : J.WEqualsLocallyBijective (Type w) :=
    typeSheafificationOfSlices_wEqualsLocallyBijective J
  exact ⟨hSheafify, hLocallyBijective⟩

end HodgeAtoms.Stack
