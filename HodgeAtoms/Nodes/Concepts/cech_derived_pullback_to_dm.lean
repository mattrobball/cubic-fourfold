module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structureSheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

/-- The standard derived category of modules on the total small étale site
`SimplicialSpaceEtaleSite U`, with its jointly-surjective étale topology and the
structure sheaf `SimplicialSpaceEtaleSite.structureSheaf U`, with morphisms in the
next universe. -/
@[reducible] def cechSiteHasDerivedCategory (U : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}) :
    HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U))) :=
  letI := derivedSheafLocallySmall (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U))
  MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U))) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))))




end HodgeAtoms.Stack
