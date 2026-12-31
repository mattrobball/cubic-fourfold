module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import TauCeti.CategoryTheory.Sites.Continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex.api
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Abelian

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe w v u

/-- Degreewise restriction on derived categories with its localization factorization. -/
noncomputable def overPullbackDerivedFactorization
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
    [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)] :
    let R := overPullbackCochainComplex J U AddCommGrpCat.{w}
    Σ RD : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤
        DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}),
      (DerivedCategory.Q ⋙ RD ≅ R ⋙ DerivedCategory.Q) := by
  dsimp only
  let S := J.overPullback AddCommGrpCat.{w} U
  have : HasSheafify J AddCommGrpCat.{w} := (abelianSheafification_of_slices J).1
  have : J.WEqualsLocallyBijective AddCommGrpCat.{w} := (abelianSheafification_of_slices J).2
  let : Preadditive (Sheaf J AddCommGrpCat.{w}) := hA.toPreadditive
  let : Preadditive (Sheaf (J.over U) AddCommGrpCat.{w}) := hU.toPreadditive
  let zJ := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  let zU := @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  let : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := zJ
  let : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := zU
  have : IsNormalEpiCategory (Sheaf J AddCommGrpCat.{w}) := hA.toIsNormalEpiCategory
  have : Balanced (Sheaf J AddCommGrpCat.{w}) := balanced_of_strongEpiCategory
  have : S.PreservesEpimorphisms :=
    (CategoryTheory.Functor.preservesEpimorphisms_sheafPushforwardContinuous (Over.forget U))
      AddCommGrpCat.{w} (J.over U) J
  have : PreservesFiniteLimits S := by
    change PreservesFiniteLimits ((Over.forget U).sheafPushforwardContinuous
      AddCommGrpCat.{w} (J.over U) J)
    infer_instance
  have hZero : S.PreservesZeroMorphisms := inferInstance
  have : S.Additive := S.additive_of_preserves_binary_products
  have : S.PreservesHomology := S.preservesHomology_of_preservesEpis_and_kernels
  have : PreservesFiniteColimits S := S.preservesFiniteColimits_of_preservesHomology
  refine ⟨S.mapDerivedCategory, ?_⟩
  refine S.mapDerivedCategoryFactors ≪≫ eqToIso ?_
  exact congrArg (fun T => T ⋙ (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})))
    (overPullbackCochainComplex_eq_mapHomologicalComplex J U AddCommGrpCat.{w} hZero).symm
/-- Degreewise restriction of cochain complexes to a slice site factors through
derived localization. -/
@[blueprint "over_pullback_derived_factorization"]
theorem overPullback_hasDerivedFactorization
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
    [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)] :
    let R := overPullbackCochainComplex J U AddCommGrpCat.{w}
    ∃ RD : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤
        DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}),
      Nonempty (DerivedCategory.Q ⋙ RD ≅ R ⋙ DerivedCategory.Q) := by
  let data := overPullbackDerivedFactorization (hA := hA) (hU := hU) J U
  exact ⟨data.1, ⟨data.2⟩⟩


end HodgeAtoms.Stack
