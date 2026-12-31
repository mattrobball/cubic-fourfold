module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_diag
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.atlas_vanishing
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

variable {X B S : StackInGroupoids.{u}}

/-- Vanishing of the diagonal correction needs only a comparison of atlases.
The doubled diagram gives the two faces without a covering condition on the comparison. -/
theorem smoothAtlasCorrection_isZero_general
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (j : aB.U ⟶ aS.U) (c : ofPresheafHom (yoneda.map j) ≫ aS.map ≅ aB.map ≫ h)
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

/-- Under the identity of the stack, base change along the diagonal identifies
the relative differential module with the vanishing correction. -/
theorem smoothAtlasRelativeDifferentials_isZero
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (a b : SmoothAtlas X.toSchPseudofunctor) (j : b.U ⟶ a.U)
    (c : ofPresheafHom (yoneda.map j) ≫ a.map ≅ b.map ≫ 𝟙 X.toSchPseudofunctor)
    (_hp : ∀ n, smoothSpaceHom ((smoothAtlasCechMap (𝟙 X.toSchPseudofunctor)
      hX.isAlgebraicStack hX.isAlgebraicStack a b j c).app n)) :
    let p := smoothAtlasCechMap (𝟙 X.toSchPseudofunctor)
      hX.isAlgebraicStack hX.isAlgebraicStack a b j c
    let ε : RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
        (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX.isAlgebraicStack b)) :=
      relativeCotangentAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) b hX
    Limits.IsZero ((unboundedTotalDirectImage ε).obj ((DerivedCategory.singleFunctor _ 0).obj
      (sheafDifferentialPair (Ringed p).structureMap).1)) :=
  let U := representedSmoothCech X hX.isAlgebraicStack b
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) b hX
  let hz := smoothAtlasCorrection_isZero_general (𝟙 X.toSchPseudofunctor)
    hX.isAlgebraicStack hX.isAlgebraicStack a b j c hX b (𝟙 U)
  let i := (smoothAtlasRelativeDifferentials_diagonalIso hX.isAlgebraicStack a b j c).some
  Limits.IsZero.of_iso hz ((unboundedTotalDirectImage ε).mapIso
    ((DerivedCategory.singleFunctor _ 0).mapIso i))

end HodgeAtoms.Stack
