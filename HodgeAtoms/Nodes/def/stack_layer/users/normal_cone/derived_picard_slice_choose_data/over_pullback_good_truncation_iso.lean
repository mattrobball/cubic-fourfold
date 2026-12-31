module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_map_iso
import TauCeti.CategoryTheory.Sites.Continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex.api
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe w v u

/-- The good-truncation natural isomorphism for degreewise slice pullback. -/
noncomputable def overPullbackGoodTruncationIso
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
    [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    let R := overPullbackCochainComplex J U AddCommGrpCat.{w}
    ∀ {z'J : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w})}
      [hKJ : @HasKernels (Sheaf J AddCommGrpCat.{w}) _ z'J]
      [hCJ : @HasCokernels (Sheaf J AddCommGrpCat.{w}) _ z'J]
      {z'U : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w})}
      [hKU : @HasKernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ z'U]
      [hCU : @HasCokernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ z'U],
      let T := @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) z'J hKJ hCJ
      let TU := @transportedGoodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) z'U hKU hCU
      (T ⋙ S.mapArrow ≅ R ⋙ TU) := by
  intro S R
  let zJ : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  let zU : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  intro z'J hKJ hCJ z'U hKU hCU T TU
  obtain rfl : z'J = zJ := Subsingleton.elim _ _
  obtain rfl : z'U = zU := Subsingleton.elim _ _
  have hExact : PreservesFiniteLimits S ∧ PreservesFiniteColimits S ∧
      @Functor.PreservesZeroMorphisms _ _ _ _ zJ zU S := by
    have : HasSheafify J AddCommGrpCat.{w} := (abelianSheafification_of_slices J).1
    have : J.WEqualsLocallyBijective AddCommGrpCat.{w} := (abelianSheafification_of_slices J).2
    let : Preadditive (Sheaf J AddCommGrpCat.{w}) := hA.toPreadditive
    let : Preadditive (Sheaf (J.over U) AddCommGrpCat.{w}) := hU.toPreadditive
    let : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := zJ
    let : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := zU
    have : IsNormalEpiCategory (Sheaf J AddCommGrpCat.{w}) := hA.toIsNormalEpiCategory
    have : Balanced (Sheaf J AddCommGrpCat.{w}) := balanced_of_strongEpiCategory
    have : S.PreservesEpimorphisms :=
      (CategoryTheory.Functor.preservesEpimorphisms_sheafPushforwardContinuous (Over.forget U))
        AddCommGrpCat.{w} (J.over U) J
    have hLim : PreservesFiniteLimits S := by
      change PreservesFiniteLimits ((Over.forget U).sheafPushforwardContinuous
        AddCommGrpCat.{w} (J.over U) J)
      infer_instance
    have hZ : S.PreservesZeroMorphisms := inferInstance
    have : S.Additive := S.additive_of_preserves_binary_products
    have : S.PreservesHomology := S.preservesHomology_of_preservesEpis_and_kernels
    exact ⟨hLim, S.preservesFiniteColimits_of_preservesHomology, hZ⟩
  let eGood :=
    @goodTruncationNatIso _ _ _ _ zJ zU hKJ hCJ hKU hCU S hExact.2.2 hExact.1 hExact.2.1
  refine Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (transportComplexZero zJ zJ) eGood ≪≫
    eqToIso ?_
  change transportComplexZero zJ zJ ⋙
      @Functor.mapHomologicalComplex ℤ _ _ _ _ zJ zU S hExact.2.2 (.up ℤ) ⋙
      @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU hCU =
    R ⋙ (transportComplexZero zU zU ⋙
        @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU hCU)
  have hIdJ : transportComplexZero zJ zJ = 𝟭 _ := rfl
  have hIdU : transportComplexZero zU zU = 𝟭 _ := rfl
  rw [hIdJ, hIdU, Functor.id_comp, Functor.id_comp]
  exact congrArg (fun F => F ⋙ @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU hCU)
    (overPullbackCochainComplex_eq_mapHomologicalComplex J U AddCommGrpCat.{w} hExact.2.2).symm
/-- Transported good truncation commutes with degreewise pullback to a slice site
up to natural isomorphism. -/
@[blueprint "over_pullback_good_truncation_iso"]
theorem overPullback_goodTruncationIso
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
    [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    let R := overPullbackCochainComplex J U AddCommGrpCat.{w}
    ∀ {z'J : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w})}
      [hKJ : @HasKernels (Sheaf J AddCommGrpCat.{w}) _ z'J]
      [hCJ : @HasCokernels (Sheaf J AddCommGrpCat.{w}) _ z'J]
      {z'U : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w})}
      [hKU : @HasKernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ z'U]
      [hCU : @HasCokernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ z'U],
      let T := @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) z'J hKJ hCJ
      let TU := @transportedGoodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) z'U hKU hCU
      Nonempty (T ⋙ S.mapArrow ≅ R ⋙ TU) := by
  intro S R z'J hKJ hCJ z'U hKU hCU T TU
  exact ⟨overPullbackGoodTruncationIso (hA := hA) (hU := hU) J U⟩


end HodgeAtoms.Stack
