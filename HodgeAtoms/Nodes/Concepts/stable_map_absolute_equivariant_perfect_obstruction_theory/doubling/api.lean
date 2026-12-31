module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.projection_eta.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_diagonal
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reindex_section
public import HodgeAtoms.Nodes.Concepts.cech_ringed_split_pair.canonical_retraction

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechAgrees
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechAgrees
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechRetracts
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechRetracts
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.criterion
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
universe u
attribute [local instance] _root_.Child1

theorem doubleCech_isZero
    (Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
    (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y)
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u+1}}
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf Y)))]
    (φ : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf Y))
    (M : SheafOfModules.{u+1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      Y)))
    (he : DoubleCechAgrees Y δ hp hq φ)
    (hr : DoubleCechRetracts Y δ hp hq M) :
    IsZero ((unboundedTotalDirectImage φ).obj ((DerivedCategory.singleFunctor _ 0).obj M)) :=
  reindexSection_directImage_isZero Y δ hp hq φ M ⟨he, hr⟩


end HodgeAtoms.Stack
