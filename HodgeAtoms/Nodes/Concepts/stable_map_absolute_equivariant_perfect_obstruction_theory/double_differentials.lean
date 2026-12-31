module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechRetracts
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.pullback_retraction
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.double_glue.api

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite

universe u
set_option backward.isDefEq.respectTransparency true
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {X B S : StackInGroupoids.{u}}
theorem doubleCech_split_differential_retraction
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (j : aB.U ⟶ aS.U) (c : ofPresheafHom (yoneda.map j) ≫ aS.map ≅ aB.map ≫ h)
    (Y : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u})
    (k : Y ⟶ representedSmoothCech B hB aB)
    (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
    (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y) :
      let D := smoothAtlasSplitPair h hB hS aS aB j c
      let M := (modulePullback _ _ (Ringed k)).obj ((modulePullback _ _ (Ringed D.d)).obj
        (sheafDifferentialPair (Ringed D.p₁).structureMap).1)
      DoubleCechRetracts Y δ hp hq M :=
  let D := smoothAtlasSplitPair h hB hS aS aB j c
  ((gluesDoubled_iff D.p₁).2
    (smoothAtlasSplitPair_double_existsUnique h hB hS aS aB j c)).doubleCechRetracts
      D.d D.hd₁ k δ hp hq

end HodgeAtoms.Stack
