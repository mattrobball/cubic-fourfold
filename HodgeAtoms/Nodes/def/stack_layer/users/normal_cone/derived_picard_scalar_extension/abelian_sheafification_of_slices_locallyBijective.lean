module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_scalar_extension.type_sheafification_of_slices
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_scalar_extension.addCommGrp_forget_preservesSheafification

@[expose] public section

open CategoryTheory Functor

namespace HodgeAtoms.Stack

universe u v w

/-- Slice sheafification for sets gives the locally bijective criterion for abelian sheafification. -/
@[blueprint "abelian_sheafification_of_slices_locallyBijective"]
theorem abelianSheafification_of_slices_locallyBijective
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}] :
    J.WEqualsLocallyBijective AddCommGrpCat.{w} := by
  obtain ⟨h₁, h₂⟩ := typeSheafification_of_slices J
  have := addCommGrp_forget_preservesSheafification J
  have hW (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
      J.W (whiskerRight (toSheafify J P) (forget AddCommGrpCat.{w})) :=
    J.W_of_preservesSheafification _ _ (J.W_toSheafify P)
  have (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
      Presheaf.IsLocallyInjective J (toSheafify J P) :=
    (Presheaf.isLocallyInjective_forget_iff J _).1 (hW P).isLocallyInjective
  have (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
      Presheaf.IsLocallySurjective J (toSheafify J P) :=
    (Presheaf.isLocallySurjective_iff_whisker_forget J _).2 (hW P).isLocallySurjective
  exact GrothendieckTopology.WEqualsLocallyBijective.mk' (J := J) (A := AddCommGrpCat.{w})

end HodgeAtoms.Stack
