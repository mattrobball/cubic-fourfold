module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_tensor
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The canonical bidual map of a perfect complex on the small étale site is invertible. -/
@[blueprint "etale_perfect_bidual"]
theorem etalePerfectBidual (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (P : (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategory) :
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
    IsIso (TauCeti.doubleDualMap (e.functor.obj P.obj.obj)) := by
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
  let Y := e.functor.obj P.obj.obj
  letI : IsIso ((TauCeti.dualTensorIhom Y).app Y) :=
    (etalePerfectDualTensor X hX P.obj P.property).1
  change IsIso (TauCeti.doubleDualMap Y)
  letI : ExactPairing (((CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op Y)) Y :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := Y)
  exact TauCeti.isIso_doubleDualMap_of_exactPairing (((CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op Y))

end HodgeAtoms.Stack
