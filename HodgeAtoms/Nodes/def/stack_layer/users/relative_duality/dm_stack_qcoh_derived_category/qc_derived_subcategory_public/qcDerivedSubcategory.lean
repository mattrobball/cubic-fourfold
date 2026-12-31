module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory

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


/-- The objects with quasi-coherent cohomology on the small étale site of `X`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory"]
def qcDerivedSubcategory (X : SchPseudofunctor.{u}) :
    ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X))) :=
  chartQcDerivedSubcategory X @Etale


end HodgeAtoms.Stack
