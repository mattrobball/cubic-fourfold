module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_tensor_left_dual_of_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_tensor_transport_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_tensor_dual_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_tensor_dual_locally_perfect

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The canonical dual-tensor comparison at a perfect complex is invertible,
and its internal-Hom dual belongs to the same full subcategory of perfect complexes. -/
@[blueprint "etale_perfect_dual_tensor"]
theorem etalePerfectDualTensor
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (P : (qcDerivedSubcategory X.toSchPseudofunctor).FullSubcategory)
    (_hP : etaleLocallyPerfect X.toSchPseudofunctor P) :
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
    let D := ((CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op Y)
    IsIso ((TauCeti.dualTensorIhom Y).app Y) ∧
      ∃ hD : qcDerivedSubcategory X.toSchPseudofunctor (e.inverse.obj D),
        etaleLocallyPerfect X.toSchPseudofunctor ⟨e.inverse.obj D, hD⟩ := by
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
  let D := ((CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op Y)
  constructor
  · obtain ⟨I, U, hInv, hcover, hch⟩ := etalePerfectDualTensor_transport_charts X hX P _hP
    exact (TauCeti.nonempty_hasLeftDual_iff_isIso_dualTensorIhom_app).mp
      (etalePerfectDualTensor_leftDual_of_chart_presentations (R := R) U hcover Y hInv hch)
  · have hD : qcDerivedSubcategory X.toSchPseudofunctor (e.inverse.obj D) :=
      etalePerfectDualTensorDualQc X hX P _hP
    exact ⟨hD, etalePerfectDualTensorDualLocallyPerfect X hX P _hP hD⟩

end HodgeAtoms.Stack
