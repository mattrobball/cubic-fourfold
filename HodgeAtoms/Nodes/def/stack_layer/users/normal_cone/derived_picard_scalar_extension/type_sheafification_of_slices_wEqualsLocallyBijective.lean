module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.CategoryTheory.Sites.Sheafification.SheafificationFromSlices

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

private lemma hasSheafify_type_large
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) :
    HasSheafify J (Type (max u v w)) := by
  have : ∀ X : C, Small.{max u v w, max u v} (J.Cover X)ᵒᵖ := fun _ => inferInstance
  infer_instance

private lemma wEqualsLocallyBijective_type_large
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

private lemma isLocallyInjective_whiskerRight_uliftFunctor_type
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {P Q : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q) [hf : Presheaf.IsLocallyInjective J f] :
    Presheaf.IsLocallyInjective J (Functor.whiskerRight f uliftFunctor.{max u v, w}) where
  equalizerSieve_mem {X} x y hxy := by
    have hxy' : f.app X x.down = f.app X y.down := congrArg ULift.down hxy
    refine J.superset_covering ?_ (hf.equalizerSieve_mem x.down y.down hxy')
    intro Y g hg
    exact congrArg ULift.up hg

private lemma isLocallySurjective_whiskerRight_uliftFunctor_type
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {P Q : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q) [hf : Presheaf.IsLocallySurjective J f] :
    Presheaf.IsLocallySurjective J (Functor.whiskerRight f uliftFunctor.{max u v, w}) where
  imageSieve_mem {X} x := by
    refine J.superset_covering ?_ (hf.imageSieve_mem x.down)
    rintro Y g ⟨y, hy⟩
    exact ⟨ULift.up y, congrArg ULift.up hy⟩

private lemma essImage_sheafCompose_uliftFunctor_type
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (Q : Sheaf J (Type (max u v w)))
    (h : ∀ X, uliftFunctor.{max u v, w}.essImage (Q.obj.obj X)) :
    (sheafCompose J uliftFunctor.{max u v, w}).essImage Q := by
  let U := uliftFunctor.{max u v, w}
  let P := Functor.essImage.liftFunctor Q.obj U h
  let e : P ⋙ U ≅ Q.obj := Functor.essImage.liftFunctorCompIso Q.obj U h
  exact ⟨⟨P, Presheaf.isSheaf_of_isSheaf_comp J P U ((Presheaf.isSheaf_of_iso_iff e).2 Q.property)⟩,
    ⟨ObjectProperty.isoMk _ e⟩⟩

private lemma essImage_sheafify_uliftFunctor_type
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J (Type (max u v w))]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    (P : Cᵒᵖ ⥤ Type w) :
    (sheafCompose J uliftFunctor.{max u v, w}).essImage
      ((presheafToSheaf J (Type (max u v w))).obj
        (P ⋙ uliftFunctor.{max u v, w})) := by
  have : J.WEqualsLocallyBijective (Type (max u v w)) := wEqualsLocallyBijective_type_large J
  let U := uliftFunctor.{max u v, w}
  let Q := (presheafToSheaf J (Type (max u v w))).obj (P ⋙ U)
  apply essImage_sheafCompose_uliftFunctor_type J Q
  intro X
  have : HasSheafify (J.over X.unop) (Type (max u v w)) := hasSheafify_type_large (J.over X.unop)
  have : (J.over X.unop).WEqualsLocallyBijective (Type (max u v w)) :=
    wEqualsLocallyBijective_type_large (J.over X.unop)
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
    have : Presheaf.IsLocallyInjective (J.over X.unop) b :=
      isLocallyInjective_whiskerRight_uliftFunctor_type (J.over X.unop)
        (_root_.CategoryTheory.toSheafify (J.over X.unop) P₀)
    have : Presheaf.IsLocallySurjective (J.over X.unop) b :=
      isLocallySurjective_whiskerRight_uliftFunctor_type (J.over X.unop)
        (_root_.CategoryTheory.toSheafify (J.over X.unop) P₀)
    exact (J.over X.unop).W_of_isLocallyBijective b
  let e := Stacks.CategoryTheory.ObjectProperty.isoOfLocalMaps (Presheaf.IsSheaf (J.over X.unop)) a b ha hb
    (Q.over X.unop).property ((sheafCompose (J.over X.unop) U).obj Q₀).property
  exact ⟨Q₀.obj.obj (op (Over.mk (𝟙 X.unop))), ⟨(e.app (op (Over.mk (𝟙 X.unop)))).symm⟩⟩

private lemma exists_adjunction_iso_sheafCompose_uliftFunctor_type
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J (Type (max u v w))]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    ∃ (L : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf J (Type w))
      (_ : ((Functor.whiskeringRight Cᵒᵖ _ _).obj uliftFunctor.{max u v, w} ⋙
        presheafToSheaf J (Type (max u v w))) ≅
          L ⋙ sheafCompose J uliftFunctor.{max u v, w}),
      Nonempty (L ⊣ sheafToPresheaf J (Type w)) := by
  let U := uliftFunctor.{max u v, w}
  let iP := (Functor.whiskeringRight Cᵒᵖ _ _).obj U
  let iS := sheafCompose J U
  let G := iP ⋙ presheafToSheaf J (Type (max u v w))
  have h (P) : iS.essImage (G.obj P) := essImage_sheafify_uliftFunctor_type J P
  let e : G ≅ Functor.essImage.liftFunctor G iS h ⋙ iS :=
    (Functor.essImage.liftFunctorCompIso G iS h).symm
  exact ⟨_, e, ⟨(sheafificationAdjunction J (Type (max u v w))).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful iP)
    (Functor.FullyFaithful.ofFullyFaithful iS) e (Iso.refl _)⟩⟩

/-- The local criterion for sheafification on every slice gives the criterion on the site. -/
@[blueprint "type_sheafification_of_slices_wEqualsLocallyBijective"]
theorem typeSheafificationOfSlices_wEqualsLocallyBijective
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type w)]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    J.WEqualsLocallyBijective (Type w) := by
  have : HasSheafify J (Type (max u v w)) := hasSheafify_type_large J
  have : J.WEqualsLocallyBijective (Type (max u v w)) := wEqualsLocallyBijective_type_large J
  let U := uliftFunctor.{max u v, w}
  let iP := (Functor.whiskeringRight Cᵒᵖ _ _).obj U
  let iS := sheafCompose J U
  let G := iP ⋙ presheafToSheaf J (Type (max u v w))
  obtain ⟨L, e, ⟨adj⟩⟩ := exists_adjunction_iso_sheafCompose_uliftFunctor_type.{u, v, w} J
  change G ≅ L ⋙ iS at e
  refine ⟨fun {P Q} f => ?_⟩
  rw [J.W_iff_isIso_map_of_adjunction adj, ← isIso_iff_of_reflects_iso (L.map f) iS]
  have he : iS.map (L.map f) = e.inv.app P ≫ G.map f ≫ e.hom.app Q := by
    rw [e.hom.naturality]
    simp
  rw [he, isIso_comp_left_iff, isIso_comp_right_iff]
  change IsIso ((presheafToSheaf J (Type (max u v w))).map (Functor.whiskerRight f U)) ↔ _
  rw [← J.W_iff, J.W_iff_isLocallyBijective]
  refine ⟨fun ⟨hi, hs⟩ => ⟨⟨fun {X} x y hxy => ?_⟩, ⟨fun {X} x => ?_⟩⟩, fun ⟨_, _⟩ =>
    ⟨isLocallyInjective_whiskerRight_uliftFunctor_type J f,
      isLocallySurjective_whiskerRight_uliftFunctor_type J f⟩⟩
  · convert hi.equalizerSieve_mem (ULift.up x) (ULift.up y) (congrArg ULift.up hxy) using 1
    ext V i
    exact ULift.ext_iff.symm
  · refine J.superset_covering ?_ (hs.imageSieve_mem (ULift.up x))
    rintro V i ⟨y, hy⟩
    exact ⟨y.down, congrArg ULift.down hy⟩

end HodgeAtoms.Stack
