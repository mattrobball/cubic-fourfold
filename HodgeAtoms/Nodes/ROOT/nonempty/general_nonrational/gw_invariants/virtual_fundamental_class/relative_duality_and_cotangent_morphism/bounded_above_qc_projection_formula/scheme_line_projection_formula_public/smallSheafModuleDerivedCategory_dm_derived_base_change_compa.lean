module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Localization.LocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf (canonicalProjectionMorphism moduleDirectImage)
open scoped CategoryTheory

namespace HodgeAtoms

universe u w

namespace Stack

instance smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
    {C : Type w} [SmallCategory.{w} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    HasDerivedCategory.{w} (SheafOfModules.{w} R) := by
  letI : LocallySmall.{w} _ := private_decl% (HodgeAtoms.derivedSheafLocallySmall R)
  exact MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{w} R) (ComplexShape.up ℤ))
      (@DerivedCategory.Q (SheafOfModules.{w} R) _ _ (HasDerivedCategory.standard _))

end Stack


end HodgeAtoms
