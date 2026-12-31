module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.over_pullback_good_truncation_iso
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.over_pullback_good_truncation_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex.api

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe w v u

/-- Whole-isomorphism normalization of `overPullbackGoodTruncationIso` at the
abelian zero structures: it is the exact-functor comparison
`goodTruncationNatIso`, transported along the identification of the transported
truncation arrows with the plain truncation arrows and of
`overPullbackCochainComplex` with the degreewise map functor. -/
theorem overPullbackGoodTruncationIso_normalized
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
    [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    let zJ : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    let zU : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    let R := overPullbackCochainComplex J U AddCommGrpCat.{w}
    ∀ [hS0 : @Functor.PreservesZeroMorphisms _ _ _ _ zJ zU S]
      [PreservesFiniteLimits S] [PreservesFiniteColimits S]
      [hKJ : @HasKernels (Sheaf J AddCommGrpCat.{w}) _ zJ]
      [hCJ : @HasCokernels (Sheaf J AddCommGrpCat.{w}) _ zJ]
      [hKU : @HasKernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU]
      [hCU : @HasCokernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU],
    let T := @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zJ zJ hKJ hCJ
    let TU := @transportedGoodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _
      zU zU hKU hCU
    (@overPullbackGoodTruncationIso _ _ J U hA hU _ _ zJ hKJ hCJ zU hKU hCU :
      T ⋙ S.mapArrow ≅ R ⋙ TU) =
    eqToIso (show T ⋙ S.mapArrow =
      @goodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zJ hKJ hCJ ⋙ S.mapArrow from rfl) ≪≫
    @goodTruncationNatIso _ _ _ _ zJ zU hKJ hCJ hKU hCU S hS0 _ _ ≪≫
    eqToIso (show @Functor.mapHomologicalComplex ℤ _ _ _ _ zJ zU S hS0 (.up ℤ) ⋙
        @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU hCU =
      R ⋙ TU by
      have hId : transportComplexZero zU zU = 𝟭 _ := rfl
      show _ = overPullbackCochainComplex J U AddCommGrpCat.{w} ⋙
        (transportComplexZero zU zU ⋙
        @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU hCU)
      rw [hId, Functor.id_comp,
        overPullbackCochainComplex_eq_mapHomologicalComplex J U AddCommGrpCat.{w} hS0]) := by
  intro S zJ zU R hS0 _ _ hKJ hCJ hKU hCU T TU
  apply Iso.ext
  apply NatTrans.ext
  funext K
  show ((Functor.associator (transportComplexZero zJ zJ)
      (@goodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zJ hKJ hCJ) S.mapArrow) ≪≫
    Functor.isoWhiskerLeft (transportComplexZero zJ zJ)
      (@goodTruncationNatIso _ _ _ _ zJ zU hKJ hCJ hKU hCU S hS0 _ _) ≪≫
    eqToIso (show transportComplexZero zJ zJ ⋙
        @Functor.mapHomologicalComplex ℤ _ _ _ _ zJ zU S hS0 (.up ℤ) ⋙
        @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU hCU =
      overPullbackCochainComplex J U AddCommGrpCat.{w} ⋙
        (transportComplexZero zU zU ⋙
        @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU hCU) by
      rw [show transportComplexZero zJ zJ = 𝟭 _ from rfl,
        show transportComplexZero zU zU = 𝟭 _ from rfl, Functor.id_comp, Functor.id_comp,
        overPullbackCochainComplex_eq_mapHomologicalComplex J U AddCommGrpCat.{w} hS0])).hom.app K = _
  simp
  rfl

end HodgeAtoms.Stack
