module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.truncated_picard_pushforward_kernel_cokernel_iso
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.additive_quotient_pushforward_equivalence_kernel_cokernel
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_data_existence_generic_build

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe u v w

set_option linter.style.haveILetI false

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- A quasi-isomorphism of cochain complexes induces an additive equivalence on the chosen
additive quotient pushforwards of its good truncation arrows. -/
theorem additiveQuotientPushforward_isEquivalence_of_quasiIso
    (T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w}))
    (W : MorphismProperty (@CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _))
    (hT : T = transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive))
    (hW : W = (by
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
        @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      exact HomologicalComplex.quasiIso (Sheaf J AddCommGrpCat.{w}) (.up ℤ))) :
    ∀ {K L : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
      (f : K ⟶ L), W f →
      PicardStackDiagram.IsEquivalence (additiveQuotientPushforward J (T.map f)) := by
  intro K L f hf
  have hfun :
      transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) =
      @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) _ _ :=
    transportedGoodTruncationArrow_congr (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
      (inferInstance : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}))
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
      _ _ _ _
  have hT' : T = @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) _ _ :=
    hT.trans hfun
  have hkerCoker := truncatedPicardPushforward_kernel_cokernel_iso
    (A := Sheaf J AddCommGrpCat.{w}) (hA := hA) T W hT' hW f hf
  have h1 : IsIso (Limits.kernel.map (T.obj K).hom (T.obj L).hom
      (T.map f).left (T.map f).right ((T.map f).w).symm) := by
    convert hkerCoker.1 using 2 <;> exact Subsingleton.elim _ _
  have h2 : IsIso (Limits.cokernel.map (T.obj K).hom (T.obj L).hom
      (T.map f).left (T.map f).right (T.map f).w) := by
    convert hkerCoker.2 using 2 <;> exact Subsingleton.elim _ _
  exact additiveQuotientPushforward_isEquivalence_of_kernel_cokernel_iso_chosen J
    (T.map f) h1 h2

end HodgeAtoms.Stack
