module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_qcoh_reflects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh_affine_site
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

/-- Every cohomology module of the descended cotangent complex is quasi-coherent after
restriction to an affine object of the small étale site. -/
@[blueprint "relative_dm_cotangent_qcoh_affine_restriction"]
theorem relativeDmCotangent_affineRestriction_isQuasicoherent
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (i : ℤ) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : IsAffineEtaleObject U) :
    ((((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
      (RelativeDmCotangentPresentation.cotangentObject hX hS P))).over U).IsQuasicoherent := by
  obtain ⟨e, hE, hEInv, φ, hiso, hadj, hq⟩ :=
    relativeDmCotangent_affineEtaleSite_cohomology_isQuasicoherent P hX hS i U hU
  exact dmEtaleSlice_qcoh_reflects e hE hEInv φ hiso hadj _ hq

end HodgeAtoms.Stack
