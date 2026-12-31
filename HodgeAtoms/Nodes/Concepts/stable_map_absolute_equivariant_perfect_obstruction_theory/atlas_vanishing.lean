module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_agreement
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_differentials
public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency true
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

theorem doubleCech_isZero_of_retraction
    (Y : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u})
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u+1}}
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    (φ : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf Y))
    (M : SheafOfModules.{u+1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf Y)))
    (he : ∃ (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
      (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y),
      DoubleCechAgrees Y δ hp hq φ)
    (hr : ∀ (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
      (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y),
      DoubleCechRetracts Y δ hp hq M) :
    Limits.IsZero ((unboundedTotalDirectImage φ).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  obtain ⟨δ, hp, hq, ha⟩ := he
  exact doubleCech_isZero Y δ hp hq φ M ha (hr δ hp hq)

variable {X B S : StackInGroupoids.{u}}
theorem doubleCech_augmentation_zero
    (hX : IsDeligneMumford X) (aX : SmoothAtlas X.toSchPseudofunctor)
    (M : SheafOfModules.{u+1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X hX.isAlgebraicStack aX))))
    (hr : let Y := representedSmoothCech X hX.isAlgebraicStack aX
          ∀ (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
            (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y),
            DoubleCechRetracts Y δ hp hq M) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) aX hX
    Limits.IsZero ((unboundedTotalDirectImage ε).obj ((DerivedCategory.singleFunctor _ 0).obj M)) :=
  doubleCech_isZero_of_retraction (R := structureSheafCommRing X.toSchPseudofunctor)
    (representedSmoothCech X hX.isAlgebraicStack aX)
    (relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) aX hX)
    M (doubleCech_augmentation_agree hX aX) hr

theorem doubleCech_augmentation_pullback_zero
    {U : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (M : SheafOfModules.{u+1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))
    (H : ∀ (Y : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}) (k : Y ⟶ U)
      (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
      (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y),
      DoubleCechRetracts Y δ hp hq ((modulePullback _ _ (Ringed k)).obj M))
    (hX : IsDeligneMumford X) (aX : SmoothAtlas X.toSchPseudofunctor)
    (k : representedSmoothCech X hX.isAlgebraicStack aX ⟶ U) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) aX hX
    Limits.IsZero ((unboundedTotalDirectImage ε).obj ((DerivedCategory.singleFunctor _ 0).obj
      ((modulePullback _ _ (Ringed k)).obj M))) :=
  doubleCech_augmentation_zero hX aX ((modulePullback _ _ (Ringed k)).obj M)
    (H (representedSmoothCech X hX.isAlgebraicStack aX) k)

theorem smoothAtlasCorrection_isZero
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (j : aB.U ⟶ aS.U) (c : ofPresheafHom (yoneda.map j) ≫ aS.map ≅ aB.map ≫ h)
    (_hlift : IsSmoothAtlasLift h aS aB j c)
    (hX : IsDeligneMumford X) (aX : SmoothAtlas X.toSchPseudofunctor)
    (k : representedSmoothCech X hX.isAlgebraicStack aX ⟶ representedSmoothCech B hB aB) :
    let D := smoothAtlasSplitPair h hB hS aS aB j c
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) aX hX
    Limits.IsZero ((unboundedTotalDirectImage ε).obj ((DerivedCategory.singleFunctor _ 0).obj
      ((modulePullback _ _ (Ringed k)).obj ((modulePullback _ _ (Ringed D.d)).obj
        (sheafDifferentialPair (Ringed D.p₁).structureMap).1)))) :=
  let D := smoothAtlasSplitPair h hB hS aS aB j c
  doubleCech_augmentation_pullback_zero (U := representedSmoothCech B hB aB)
    ((modulePullback _ _ (Ringed D.d)).obj (sheafDifferentialPair (Ringed D.p₁).structureMap).1)
    (doubleCech_split_differential_retraction h hB hS aS aB j c) hX aX k

end HodgeAtoms.Stack
