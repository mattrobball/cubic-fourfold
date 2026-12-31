module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.degree_tensor_additive.curve_degree_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.global_section_to_sheaf_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.invertibleSheaf_iso_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.QuasiAffine
import Oka.AlgebraicGeometry.Modules.AffineVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.Topology.Sheaves.Cohomology.Instances

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open Opposite


namespace HodgeAtoms

/-- Let `C` be a smooth connected projective curve over `ℂ` and `L` an invertible sheaf on `C`.
The degree given by the difference of Tau Ceti's degree-two truncated Euler characteristics of
`L` and `𝒪_C` (equal to the full coherent-cohomology Euler-characteristic difference by the curve
degree law) is the integral Kronecker pairing of the first Chern class of the analytification of
`L` with the complex-oriented integral fundamental class of `C(ℂ)`. The fundamental class is the
unique class characterized by the local classes of the complex-oriented charts
(`integral_complex_fundamental_class`), and the pairing is `algebraicLineBundleFirstChernClass`
evaluated against it by `TopCat.singularKronecker`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree"]
theorem normalizedCurveDegree
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf C.left) :
    letI : C.left.Over (Spec (CommRingCat.of ℂ)) := ⟨C.hom⟩
    letI : SecondCountableTopology (ComplexPoint C) :=
      generalAnalyticLineBundle_finite_type_second_countable C
    let c : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint C)) 2 :=
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 C))
    let X := TopCat.of (ComplexPoint C)
    (X.singularKronecker ℤ 2
      ((cochainModelComparison ℤ X 2).hom
        (algebraicLineBundleFirstChernClass C 1 L))).hom c =
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L := by
  intro c X
  classical
  letI : SecondCountableTopology (ComplexPoint C) :=
    generalAnalyticLineBundle_finite_type_second_countable C
  -- Instances for the curve
  have hSmooth : AlgebraicGeometry.Smooth C.hom := by
    have h := AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := 1) C.hom
    exact h
  letI : AlgebraicGeometry.Smooth C.hom := hSmooth
  have hRed : AlgebraicGeometry.IsReduced C.left := by
    have h := isReduced_of_smooth C.hom
    exact h
  have hIrred : IrreducibleSpace C.left := by
    have h := irreducibleSpace_of_smooth_connectedSpace C.hom
    exact h
  letI : AlgebraicGeometry.IsReduced C.left := hRed
  letI : IrreducibleSpace C.left := hIrred
  have hInt : AlgebraicGeometry.IsIntegral C.left := by
    have h := AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced C.left
    exact h
  letI : AlgebraicGeometry.IsIntegral C.left := hInt
  have hProperC : AlgebraicGeometry.IsProper C.hom := inferInstance
  have hProper : AlgebraicGeometry.IsProper (C.left ↘ Spec ↧ℂ) := hProperC
  letI : AlgebraicGeometry.IsProper (C.left ↘ Spec ↧ℂ) := hProper
  have hQuasiC : QuasiCompact C.hom := inferInstance
  have hQuasi : QuasiCompact (C.left ↘ Spec ↧ℂ) := hQuasiC
  letI : QuasiCompact (C.left ↘ Spec ↧ℂ) := hQuasi
  have hcurve : Order.krullDim (C.left : Type) = (1 : WithBot ℕ∞) := by
    have h := AlgebraicGeometry.SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := C.hom) (d := 1)
    simpa using h
  have hTopEq : topologicalKrullDim C.left = 1 := by
    rw [topologicalKrullDim_eq_krullDim, hcurve]
  have hTopLe : topologicalKrullDim C.left ≤ 1 := by rw [hTopEq]
  -- Twist to make both sides effective
  have hNonempty : Nonempty C.left := inferInstance
  letI : Nonempty C.left := hNonempty
  have hLinv : TauCeti.SheafOfModules.IsInvertible L.obj := L.property
  letI : TauCeti.SheafOfModules.IsInvertible L.obj := hLinv
  obtain ⟨A, hAinv, ⟨sA, hsA⟩, ⟨sLA, hsLA⟩⟩ := HodgeAtoms.twist_with_sections C hNonempty L.obj
  letI : TauCeti.SheafOfModules.IsInvertible A := hAinv
  have hBinv : TauCeti.SheafOfModules.IsInvertible (TauCeti.SheafOfModules.tensorProduct C.left.sheaf L.obj A) := by
    letI : TauCeti.SheafOfModules.IsInvertible L.obj := hLinv
    letI : TauCeti.SheafOfModules.IsInvertible A := hAinv
    exact TauCeti.SheafOfModules.IsInvertible.tensorProduct
  letI : TauCeti.SheafOfModules.IsInvertible (TauCeti.SheafOfModules.tensorProduct C.left.sheaf L.obj A) := hBinv
  -- Divisor data for A and B: sheaf sections from global values
  obtain ⟨hAsect, hsA'⟩ := HodgeAtoms.global_section_to_sheaf_section A ⟨sA, hsA⟩
  obtain ⟨hBsect, hsB'⟩ := HodgeAtoms.global_section_to_sheaf_section
    (TauCeti.SheafOfModules.tensorProduct C.left.sheaf L.obj A) ⟨sLA, hsLA⟩
  obtain ⟨_, DA, hDA, eA, _⟩ := «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier» C.left C.hom hcurve A hAsect hsA'
  obtain ⟨_, DB, hDB, eB, _⟩ := «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier» C.left C.hom hcurve (TauCeti.SheafOfModules.tensorProduct C.left.sheaf L.obj A) hBsect hsB'
  -- Effective divisor evaluation equals degree (finrank)
  have hDA_eff := HodgeAtoms.effectiveDivisorChernDegree C DA hDA
  have hDB_eff := HodgeAtoms.effectiveDivisorChernDegree C DB hDB
  -- Euler difference equals degree
  have hDA_euler := HodgeAtoms.euler_difference_is_divisor_length C.left hTopLe DA hDA
  have hDB_euler := HodgeAtoms.euler_difference_is_divisor_length C.left hTopLe DB hDB
  -- Convert Euler difference to eulerDegree via curve_degree_laws
  have hIsCurve : (C.left.IsCurveOver ℂ) := ⟨hTopEq⟩
  letI : (C.left.IsCurveOver ℂ) := hIsCurve
  have hLaws' := curveDegreeLaws (C := C.left)
  -- Extract additive and trivial facts
  have hAdd := hLaws'.2.2.1
  have hTriv := hLaws'.2.2.2.2
  -- Build InvertibleSheaf wrappers
  let A' : TauCeti.AlgebraicGeometry.InvertibleSheaf C.left := ⟨A, hAinv⟩
  let B' : TauCeti.AlgebraicGeometry.InvertibleSheaf C.left := ⟨TauCeti.SheafOfModules.tensorProduct C.left.sheaf L.obj A, hBinv⟩
  have hCartierA : DA.IsEffectiveCartier := by
    rw [DA.isEffectiveCartier_iff]
    intro x
    obtain ⟨U, hx, g, hg, hIg⟩ := hDA x
    refine ⟨U, hx, g, ?_, hIg⟩
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro y hy
    exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy)
  have hCartierB : DB.IsEffectiveCartier := by
    rw [DB.isEffectiveCartier_iff]
    intro x
    obtain ⟨U, hx, g, hg, hIg⟩ := hDB x
    refine ⟨U, hx, g, ?_, hIg⟩
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro y hy
    exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy)
  let DA' := hCartierA.toInvertibleSheaf.dual
  let DB' := hCartierB.toInvertibleSheaf.dual
  let DA'' := «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf» DA hDA
  let DB'' := «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf» DB hDB
  have eIdealA : DA.sheaf ≅ DA.toModules := HodgeAtoms.sheafToModulesIso DA
  have eIdealB : DB.sheaf ≅ DB.toModules := HodgeAtoms.sheafToModulesIso DB
  have eObjA : DA'.obj ≅ DA''.obj :=
    eqToIso (by
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
        Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]) ≪≫
      SheafOfModules.dualIso (R := C.left.sheaf) eIdealA
  have eObjB : DB'.obj ≅ DB''.obj :=
    eqToIso (by
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
        Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]) ≪≫
      SheafOfModules.dualIso (R := C.left.sheaf) eIdealB
  -- Isomorphisms to effective O(D)
  have hIsoA : (DA'.obj ≅ A) := eObjA ≪≫ eA
  have hIsoB : (DB'.obj ≅ TauCeti.SheafOfModules.tensorProduct C.left.sheaf L.obj A) := eObjB ≪≫ eB
  have hIsoA' : Nonempty (DA'.obj ≅ A'.obj) := ⟨hIsoA⟩
  have hIsoB' : Nonempty (DB'.obj ≅ B'.obj) := ⟨hIsoB⟩
  letI : Algebra ℂ Γ(DA.subscheme, ⊤) :=
    (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (DA.subschemeι ≫ C.hom).appTop).hom).toAlgebra
  letI : Algebra ℂ Γ(DB.subscheme, ⊤) :=
    (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (DB.subschemeι ≫ C.hom).appTop).hom).toAlgebra
  -- Chern evaluation for O(D) equals finrank, hence equals eulerDegree O(D)
  -- Use effectiveDivisor to get evaluation
  have hEvalA_ODE : (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 DA'))).hom c = (Module.finrank ℂ Γ(DA.subscheme, ⊤) : ℤ) := by
    have h := hDA_eff.1
    exact h.1.trans h.2
  have hEvalB_ODE : (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 DB'))).hom c = (Module.finrank ℂ Γ(DB.subscheme, ⊤) : ℤ) := by
    have h := hDB_eff.1
    exact h.1.trans h.2
  -- EulerDegree for O(D) equals finrank
  have hEulerDA'' : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ DA'' = (Module.finrank ℂ Γ(DA.subscheme, ⊤) : ℤ) := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_def]
    have hobj : DA''.obj = (@ihom C.left.Modules (inferInstance) (TauCeti.SheafOfModules.monoidalCategory C.left.sheaf) DA.toModules ((TauCeti.SheafOfModules.monoidalClosed C.left.sheaf).closed DA.toModules)).obj (SheafOfModules.unit C.left.ringCatSheaf) := rfl
    rw [hobj, AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr ℂ (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit C.left) 2]
    exact hDA_euler.2
  have hEulerDB'' : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ DB'' = (Module.finrank ℂ Γ(DB.subscheme, ⊤) : ℤ) := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_def]
    have hobj : DB''.obj = (@ihom C.left.Modules (inferInstance) (TauCeti.SheafOfModules.monoidalCategory C.left.sheaf) DB.toModules ((TauCeti.SheafOfModules.monoidalClosed C.left.sheaf).closed DB.toModules)).obj (SheafOfModules.unit C.left.ringCatSheaf) := rfl
    rw [hobj, AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr ℂ (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit C.left) 2]
    exact hDB_euler.2
  have hEulerDA : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ DA' = (Module.finrank ℂ Γ(DA.subscheme, ⊤) : ℤ) := by
    have hIso : Nonempty (DA'.obj ≅ DA''.obj) := ⟨eObjA⟩
    rw [hLaws'.2.1 DA' DA'' hIso, hEulerDA'']
  have hEulerDB : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ DB' = (Module.finrank ℂ Γ(DB.subscheme, ⊤) : ℤ) := by
    have hIso : Nonempty (DB'.obj ≅ DB''.obj) := ⟨eObjB⟩
    rw [hLaws'.2.1 DB' DB'' hIso, hEulerDB'']
  -- Transfer via isomorphism: evaluation and eulerDegree are iso-invariant
  have hEvalA : (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 A'))).hom c = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ A' := by
    have hChernIso : algebraicLineBundleFirstChernClass C 1 DA' = algebraicLineBundleFirstChernClass C 1 A' := HodgeAtoms.algebraicLineBundleFirstChernClass_of_iso C 1 hIsoA'
    have hEulerIso : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ DA' = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ A' := hLaws'.2.1 DA' A' hIsoA'
    rw [← hEulerIso, hEulerDA, ← hEvalA_ODE, hChernIso]
  have hEvalB : (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 B'))).hom c = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ B' := by
    have hChernIso : algebraicLineBundleFirstChernClass C 1 DB' = algebraicLineBundleFirstChernClass C 1 B' := HodgeAtoms.algebraicLineBundleFirstChernClass_of_iso C 1 hIsoB'
    have hEulerIso : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ DB' = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ B' := hLaws'.2.1 DB' B' hIsoB'
    rw [← hEulerIso, hEulerDB, ← hEvalB_ODE, hChernIso]
  have eBtens : B' ≅ TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L A' :=
    ObjectProperty.isoMk _ (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj L A').symm)
  have hEvalTens : (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L A')))).hom c = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L A') := by
    have hChernIso : algebraicLineBundleFirstChernClass C 1 B' = algebraicLineBundleFirstChernClass C 1 (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L A') := HodgeAtoms.algebraicLineBundleFirstChernClass_of_iso C 1 (HodgeAtoms.invertibleSheaf_iso_obj B' _ eBtens)
    have hEulerIso : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ B' = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L A') := hLaws'.2.1 B' _ (HodgeAtoms.invertibleSheaf_iso_obj B' _ eBtens)
    rw [← hEulerIso, ← hEvalB, ← hChernIso]
  -- Tensor additivity
  have hTensorE : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L A') = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L + TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ A' := hAdd L A'
  have hTensorC : algebraicLineBundleFirstChernClass C 1 (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L A') = algebraicLineBundleFirstChernClass C 1 L + algebraicLineBundleFirstChernClass C 1 A' := HodgeAtoms.algebraicLineBundleFirstChernClass_tensor C 1 L A'
  -- Pairing additive directly from linearity of cochain comparison and Kronecker map
  have hPairAdd : (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 L + algebraicLineBundleFirstChernClass C 1 A'))).hom c = (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 L))).hom c + (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 A'))).hom c := by
    have h1 : (cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 L + algebraicLineBundleFirstChernClass C 1 A') = (cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 L) + (cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 A') := map_add _ _ _
    rw [h1]
    have h2 : X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 L) + (cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 A')) = X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 L)) + X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 A')) := map_add _ _ _
    rw [h2]
    rfl
  -- Combine: evaluation L⊗A' = evaluation L + evaluation A'
  have hEvalTensor : (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L A')))).hom c = (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 L))).hom c + (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass C 1 A'))).hom c := by
    rw [hTensorC]
    exact hPairAdd
  linarith [hEvalA, hEvalTens, hTensorE, hEvalTensor]

