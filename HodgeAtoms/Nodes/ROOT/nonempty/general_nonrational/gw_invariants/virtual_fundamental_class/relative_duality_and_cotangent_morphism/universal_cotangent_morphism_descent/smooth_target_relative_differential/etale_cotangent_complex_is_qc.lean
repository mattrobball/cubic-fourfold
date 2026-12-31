module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh_affine_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.etale_cotangent_complex_affine_restriction_qc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- Every cohomology sheaf of the small étale cotangent complex of a morphism
between Deligne–Mumford stacks is quasi-coherent. -/
@[blueprint "etale_cotangent_complex_is_qc"]
theorem etaleCotangentComplexIsQC
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S)
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        (ringedToposCotangentComplex.{u + 1}
          (inducedEtaleRingedToposMorphism f hS hX))) := by
  intro i
  refine relativeDmCotangent_qcoherent_of_affineEtaleRestrictions X hX _ ?_
  intro U hU
  exact etaleCotangentComplexAffineRestrictionIsQC hX hS f i U hU

end HodgeAtoms.Stack
