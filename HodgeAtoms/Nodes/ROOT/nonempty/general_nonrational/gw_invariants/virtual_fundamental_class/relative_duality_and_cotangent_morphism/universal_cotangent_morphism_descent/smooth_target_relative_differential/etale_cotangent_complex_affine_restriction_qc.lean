module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh_affine_restriction

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- On an affine object of the small étale site of `X`, every cohomology sheaf of the
small étale cotangent complex of a morphism of Deligne–Mumford stacks is
quasi-coherent. -/
@[blueprint "etale_cotangent_complex_affine_restriction_qc"]
theorem etaleCotangentComplexAffineRestrictionIsQC
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S)
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (i : ℤ) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : IsAffineEtaleObject U) :
    (((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        (ringedToposCotangentComplex.{u + 1}
          (inducedEtaleRingedToposMorphism f hS hX))).over U).IsQuasicoherent := by
  obtain ⟨a⟩ := hS.isAlgebraicStack.nonempty_smoothAtlas
  let P : RelativeDmCotangentPresentation f :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hX hS.isAlgebraicStack a
  have hP := relativeDmCotangent_affineRestriction_isQuasicoherent P hX
    hS.isAlgebraicStack i U hU
  let e := dmCotangentPresentationIso hX hS f P
  obtain ⟨q⟩ := hP.nonempty_quasicoherentData
  exact (q.ofIsIso
    (((SheafOfModules.overFunctor _
      U).mapIso ((HomologicalComplexUpToQuasiIso.homologyFunctor _
        (ComplexShape.up ℤ) i).mapIso e).symm).hom)).isQuasicoherent

end HodgeAtoms.Stack
