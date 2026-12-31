module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# `D_qc` on the chart site and on the small étale site

Split out of `dm_stack_qcoh_derived_category.lean` (moved verbatim; names and statements unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance] HasDerivedCategory.standard



/-- The three object properties `D_qc(X)`, `D^{≤n}_qc(X)` and `D^{≥n}_qc(X)` of `D(O_X)`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.derived_category_data"]
structure QcohDerivedCategoryData (X : SchPseudofunctor.{u}) where
  D_qc : ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X)))
  D_le : ℤ → ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X)))
  D_ge : ℤ → ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X)))

end HodgeAtoms.Stack
