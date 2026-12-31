module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The comparison for the two structure sheaves with the target in the Hom
universe of derived pullback. Its last factor is the equivalence of the two
quasi-isomorphism localizations. -/
@[blueprint "etale_derived_module_equivalence"]
def etaleDerivedModuleEquivalence (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let A := SheafOfModules.{u + 1} (ringCatSheaf R)
    letI := derivedSheafLocallySmall (ringCatSheaf R)
    letI : HasDerivedCategory.{u + 1} A :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (DerivedCategory.Q (C := A))
    DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) ≌
      DerivedCategory.{u + 1} A := by
  let R := structureSheafCommRing X.toSchPseudofunctor
  let A := SheafOfModules.{u + 1} (ringCatSheaf R)
  letI := derivedSheafLocallySmall (ringCatSheaf R)
  let small := MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (DerivedCategory.Q (C := A))
  let e := (Classical.choose_spec (Classical.choose_spec
    (structureSheafDerivedModuleEquivalence X hX))).choose
  exact e.trans (Localization.uniq
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
    (@DerivedCategory.Q _ _ _ small)
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)))

end HodgeAtoms.Stack
