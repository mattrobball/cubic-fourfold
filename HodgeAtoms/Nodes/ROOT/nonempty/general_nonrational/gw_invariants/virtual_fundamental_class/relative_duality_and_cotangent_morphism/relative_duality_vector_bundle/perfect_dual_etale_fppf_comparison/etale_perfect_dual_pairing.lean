module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_tensor

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The evaluation and coevaluation of a perfect complex and its derived dual
on the small étale site, with the two triangle identities. -/
@[blueprint "etale_perfect_dual_pairing", instance_reducible]
def etalePerfectDualPairing
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (P : (qcDerivedSubcategory X.toSchPseudofunctor).FullSubcategory)
    (hP : etaleLocallyPerfect X.toSchPseudofunctor P) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let A := SheafOfModules.{u + 1} (ringCatSheaf R)
    letI := derivedSheafLocallySmall (ringCatSheaf R)
    letI : HasDerivedCategory.{u + 1} A :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
    letI := derived_monoidal_structure R
    letI := derivedSheafMonoidalClosedData R
    let e := etaleDerivedModuleEquivalence X hX
    let Y := e.functor.obj P.obj
    ExactPairing Y (((CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op Y)) := by
  let R := structureSheafCommRing X.toSchPseudofunctor
  let A := SheafOfModules.{u + 1} (ringCatSheaf R)
  letI := derivedSheafLocallySmall (ringCatSheaf R)
  letI : HasDerivedCategory.{u + 1} A :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
  letI := derived_monoidal_structure R
  letI := derived_symmetric_monoidal_tensor R
  letI := derivedSheafMonoidalClosedData R
  let e := etaleDerivedModuleEquivalence X hX
  let Y := e.functor.obj P.obj
  let D := ((CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op Y)
  letI : IsIso ((TauCeti.dualTensorIhom Y).app Y) :=
    (etalePerfectDualTensor X hX P hP).1
  letI : ExactPairing D Y := TauCeti.exactPairingOfIsIsoDualTensorIhom
  exact BraidedCategory.exactPairing_swap D Y

end HodgeAtoms.Stack
