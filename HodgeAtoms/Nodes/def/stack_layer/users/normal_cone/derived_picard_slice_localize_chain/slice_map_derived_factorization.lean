module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import TauCeti.CategoryTheory.Sites.Continuous
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe w v u

/-- Degreewise pullback along an arrow of slice sites factors through derived localization. -/
@[blueprint "slice_map_derived_factorization"]
theorem sliceMap_hasDerivedFactorization
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
    [hV : Abelian (Sheaf (J.over V) AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf (J.over V) AddCommGrpCat.{w})]
    [∀ X : Over U, HasWeakSheafify ((J.over U).over X) (Type w)]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective (Type w)] :
    let S := J.overMapPullback AddCommGrpCat.{w} f
    letI : S.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    let R := transportComplexZero
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
        inferInstance ⋙ S.mapHomologicalComplex (.up ℤ) ⋙
      transportComplexZero inferInstance
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hV.toPreadditive)
    ∃ RD : DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}) ⥤
        DerivedCategory (Sheaf (J.over V) AddCommGrpCat.{w}),
      Nonempty (DerivedCategory.Q ⋙ RD ≅ R ⋙ DerivedCategory.Q) := by
  dsimp only
  let S := J.overMapPullback AddCommGrpCat.{w} f
  have : HasSheafify (J.over U) AddCommGrpCat.{w} := (abelianSheafification_of_slices (J.over U)).1
  have : (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w} :=
    (abelianSheafification_of_slices (J.over U)).2
  let defaultU : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := inferInstance
  let defaultV : HasZeroMorphisms (Sheaf (J.over V) AddCommGrpCat.{w}) := inferInstance
  have hDefault : @Functor.PreservesZeroMorphisms _ _ _ _ defaultU defaultV S :=
    ⟨fun _ _ => rfl⟩
  let : Preadditive (Sheaf (J.over U) AddCommGrpCat.{w}) := hU.toPreadditive
  let : Preadditive (Sheaf (J.over V) AddCommGrpCat.{w}) := hV.toPreadditive
  let zU := @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  let zV := @Preadditive.preadditiveHasZeroMorphisms _ _ hV.toPreadditive
  let : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := zU
  let : HasZeroMorphisms (Sheaf (J.over V) AddCommGrpCat.{w}) := zV
  have : IsNormalEpiCategory (Sheaf (J.over U) AddCommGrpCat.{w}) := hU.toIsNormalEpiCategory
  have : Balanced (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    balanced_of_strongEpiCategory
  have : S.PreservesEpimorphisms := by
    exact (CategoryTheory.Functor.preservesEpimorphisms_sheafPushforwardContinuous (Over.map f))
      AddCommGrpCat.{w} (J.over V) (J.over U)
  have : PreservesFiniteLimits S := by
    change PreservesFiniteLimits ((Over.map f).sheafPushforwardContinuous
      AddCommGrpCat.{w} (J.over V) (J.over U))
    infer_instance
  have hZero : S.PreservesZeroMorphisms := inferInstance
  have : S.Additive := S.additive_of_preserves_binary_products
  have : S.PreservesHomology := S.preservesHomology_of_preservesEpis_and_kernels
  have : PreservesFiniteColimits S := S.preservesFiniteColimits_of_preservesHomology
  refine ⟨S.mapDerivedCategory, ⟨?_⟩⟩
  have transport_eq (a : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}))
      (b : HasZeroMorphisms (Sheaf (J.over V) AddCommGrpCat.{w}))
      (hS : @Functor.PreservesZeroMorphisms _ _ _ _ a b S) :
      transportComplexZero zU a ⋙ @Functor.mapHomologicalComplex ℤ _ _ _ _ a b S hS (.up ℤ) ⋙
        transportComplexZero b zV =
        @Functor.mapHomologicalComplex ℤ _ _ _ _ zU zV S hZero (.up ℤ) := by
    obtain rfl : a = zU := Subsingleton.elim _ _
    obtain rfl : b = zV := Subsingleton.elim _ _
    rfl
  refine S.mapDerivedCategoryFactors ≪≫ eqToIso ?_
  exact congrArg (fun T => T ⋙ (DerivedCategory.Q (C := Sheaf (J.over V) AddCommGrpCat.{w})))
    (transport_eq defaultU defaultV hDefault).symm

end HodgeAtoms.Stack
