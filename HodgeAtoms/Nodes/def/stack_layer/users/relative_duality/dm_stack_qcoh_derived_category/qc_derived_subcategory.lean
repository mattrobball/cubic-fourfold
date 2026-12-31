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

/-- `D_qc(X)` on the chart site: the objects `K` of `D(O_X) = D(Mod(O_X))` all of whose cohomology sheaves
`H^i(K)`, `i ∈ ℤ`, are quasi-coherent. -/
@[blueprint "chart_qc_derived_subcategory"]
def chartQcDerivedSubcategory (X : SchPseudofunctor.{u})
    (P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop) :
    ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (chartStructureSheaf X P))) :=
  fun K => ∀ i : ℤ, (SheafOfModules.isQuasicoherent (chartStructureSheaf X P))
    ((HomologicalComplexUpToQuasiIso.homologyFunctor
      (C := SheafOfModules.{u + 1} (chartStructureSheaf X P)) (c := ComplexShape.up ℤ) i).obj K)



end HodgeAtoms.Stack
