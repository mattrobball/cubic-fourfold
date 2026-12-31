module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence

public section

open CategoryTheory
namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

/-- The inverse first changes the localization universe and then changes rings. -/
@[blueprint "etale_derived_module_equivalence_inverse"]
theorem etaleDerivedModuleEquivalence_inverse (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X) :
    let A := SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    letI := derivedSheafLocallySmall (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
    let largeQ := @DerivedCategory.Q A _ _ (HasDerivedCategory.standard A)
    let small := MorphismProperty.hasLocalizationOfLocallySmall W largeQ
    let smallQ := @DerivedCategory.Q A _ _ small
    let changeRings := (structureSheafDerivedModuleEquivalence X hX).choose_spec.choose_spec.choose
    (etaleDerivedModuleEquivalence X hX).inverse =
      (Localization.uniq smallQ largeQ W).functor ⋙ changeRings.inverse := by
  intro A W largeQ small smallQ changeRings
  exact Equivalence.trans_inverse changeRings (Localization.uniq largeQ smallQ W)

end HodgeAtoms.Stack
