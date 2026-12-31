module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Localization
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_type_sheafification
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.type_sheafification_preservesFiniteLimits
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.type_sheafification_of_slices

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

/-- Slice sheafification for sets gives left exact sheafification for abelian presheaves. -/
@[blueprint "abelian_sheafification_of_slices_hasSheafify"]
theorem abelianSheafification_of_slices_hasSheafify
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    HasSheafify J AddCommGrpCat.{w} := by
  obtain ⟨_, _⟩ := typeSheafification_of_slices J
  obtain ⟨_, _⟩ := abelianSheafification_of_typeSheafification J
  have _ := typeSheafification_preservesFiniteLimits J
  -- forgetting the group structure preserves locally bijective maps, hence sheafification
  have : J.PreservesSheafification (forget AddCommGrpCat.{w}) := by
    constructor
    intro P Q f hf
    rw [J.W_iff_isLocallyBijective] at hf
    change J.W (Functor.whiskerRight f (forget AddCommGrpCat.{w}))
    rw [J.W_iff_isLocallyBijective]
    exact ⟨(Presheaf.isLocallyInjective_forget_iff J f).2 hf.1,
      (Presheaf.isLocallySurjective_iff_whisker_forget J f).1 hf.2⟩
  -- sheafifying and then forgetting agrees with forgetting and then sheafifying
  let e : (Functor.whiskeringRight Cᵒᵖ _ _).obj (forget AddCommGrpCat.{w}) ⋙
        presheafToSheaf J (Type w) ≅
      presheafToSheaf J AddCommGrpCat.{w} ⋙ sheafCompose J (forget AddCommGrpCat.{w}) :=
    sheafComposeNatIso J (forget AddCommGrpCat.{w})
      (sheafificationAdjunction J AddCommGrpCat.{w}) (sheafificationAdjunction J (Type w))
  have _ : Limits.PreservesFiniteLimits
      (presheafToSheaf J AddCommGrpCat.{w} ⋙ sheafCompose J (forget AddCommGrpCat.{w})) :=
    Limits.preservesFiniteLimits_of_natIso e
  have _ : Limits.PreservesFiniteLimits (sheafCompose J (forget AddCommGrpCat.{w})) := by
    have : Limits.PreservesFiniteLimits (sheafCompose J (forget AddCommGrpCat.{w}) ⋙
        sheafToPresheaf J (Type w)) :=
      inferInstanceAs (Limits.PreservesFiniteLimits (sheafToPresheaf J AddCommGrpCat.{w} ⋙
        (Functor.whiskeringRight Cᵒᵖ _ _).obj (forget AddCommGrpCat.{w})))
    exact Limits.preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J (Type w))
  have _ : Limits.ReflectsFiniteLimits (sheafCompose J (forget AddCommGrpCat.{w})) :=
    Limits.reflectsFiniteLimits_of_reflectsIsomorphisms _
  have _ : Limits.PreservesFiniteLimits (presheafToSheaf J AddCommGrpCat.{w}) :=
    Limits.preservesFiniteLimits_of_reflects_of_preserves _
      (sheafCompose J (forget AddCommGrpCat.{w}))
  exact HasSheafify.mk' J AddCommGrpCat.{w} (sheafificationAdjunction J AddCommGrpCat.{w})

end HodgeAtoms.Stack
