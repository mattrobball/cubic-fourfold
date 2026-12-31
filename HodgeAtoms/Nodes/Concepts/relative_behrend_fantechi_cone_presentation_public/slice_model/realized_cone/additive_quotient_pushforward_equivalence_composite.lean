module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.additive_quotient_pushforward_equivalence_kernel_cokernel
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.kernel_cokernel_map_composition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.truncated_picard_pushforward_kernel_cokernel_iso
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

/-- For a quasi-isomorphism of cochain complexes and an arrow isomorphism out of the truncated
codomain, the additive quotient pushforward along the composite square is an equivalence. -/
theorem additiveQuotientPushforward_isEquivalence_of_quasiIso_transport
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
      ∀ {D : Arrow (Sheaf J AddCommGrpCat.{w})} (_eIso : D ≅ T.obj L),
      PicardStackDiagram.IsEquivalence
        (additiveQuotientPushforward J (T.map f ≫ _eIso.inv)) := by
  intro K L f hf D eIso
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
  have hker1 : IsIso (Limits.kernel.map (T.obj K).hom (T.obj L).hom
      (T.map f).left (T.map f).right ((T.map f).w).symm) := by
    convert hkerCoker.1 using 2 <;> exact Subsingleton.elim _ _
  have hcoker1 : IsIso (Limits.cokernel.map (T.obj K).hom (T.obj L).hom
      (T.map f).left (T.map f).right (T.map f).w) := by
    convert hkerCoker.2 using 2 <;> exact Subsingleton.elim _ _
  haveI : IsIso eIso.inv := eIso.isIso_inv
  haveI hL : IsIso eIso.inv.left := Arrow.isIso_left eIso.inv
  haveI hR : IsIso eIso.inv.right := Arrow.isIso_right eIso.inv
  have hker2 : IsIso (Limits.kernel.map (T.obj L).hom D.hom
      eIso.inv.left eIso.inv.right eIso.inv.w.symm) := by
    let p : (T.obj L).left ≅ D.left := asIso eIso.inv.left
    let q : (T.obj L).right ≅ D.right := asIso eIso.inv.right
    haveI : IsIso (CategoryTheory.Limits.kernel.mapIso (T.obj L).hom D.hom p q
      eIso.inv.w.symm).hom := inferInstance
    simpa only [CategoryTheory.Limits.kernel.mapIso_hom, p, q, asIso_hom] using this
  have hcoker2 : IsIso (Limits.cokernel.map (T.obj L).hom D.hom
      eIso.inv.left eIso.inv.right eIso.inv.w) := by
    let p : (T.obj L).left ≅ D.left := asIso eIso.inv.left
    let q : (T.obj L).right ≅ D.right := asIso eIso.inv.right
    haveI : IsIso (CategoryTheory.Limits.cokernel.mapIso (T.obj L).hom D.hom p q
      eIso.inv.w.symm).hom := inferInstance
    simpa only [CategoryTheory.Limits.cokernel.mapIso_hom, p, q, asIso_hom] using this
  have hcomp := isIso_kernel_cokernel_map_comp (T.map f) eIso.inv
    hker1 hker2 hcoker1 hcoker2
  exact additiveQuotientPushforward_isEquivalence_of_kernel_cokernel_iso_chosen J
    (T.map f ≫ eIso.inv) hcomp.1 hcomp.2

end HodgeAtoms.Stack
