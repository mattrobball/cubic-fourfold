module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.etale_trace_unfold.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])

set_option synthInstance.maxSize 512 in
/-- Property (i) of the trace-pair comparison for one trace system, assuming that the
trace-induced duality morphism is an isomorphism: for a finite locally free sheaf `V` on the
source, the map `g ↦ Rf_*(g) ≫ D.trace` from `Hom(V[0], D.line[-1])` to
`Hom(Rf_* V[0][1], O_S)` is bijective. -/
@[blueprint "HodgeAtoms.Stack.traceProperty_of_isIso_delta"]
theorem traceProperty_of_isIso_delta
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceData f hX hS tr)
    (V : SheafOfModules.{u + 1} (Oet[X]))
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (hδ : letI := smallEtaleHasDerivedCategory X
      letI := smallEtaleHasDerivedCategory S
      IsIso (HodgeAtoms.etaleNodalTraceDuality f hX hS
        ((DerivedCategory.singleFunctor (Mod[X]) 0).obj V)
        ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj D.line) D.trace)) :
    ∀ (hAdd : (CategoryTheory.Sheaf.moduleDirectImage
        (HodgeAtoms.Stack.inducedEtaleRingedToposMorphism f hS hX)).Additive),
    letI := smallEtaleHasDerivedCategory X
    letI := smallEtaleHasDerivedCategory S
    letI := hAdd
    Function.Bijective (fun g :
        (DerivedCategory.singleFunctor (Mod[X]) 0).obj V ⟶
          (DerivedCategory.singleFunctor (Mod[X]) (-1)).obj D.line =>
      (unboundedTotalDirectImage
        (@HodgeAtoms.Stack.inducedEtaleRingedToposMorphism.{u} (X' := X) (X := S)
          f hS hX)).map g ≫ D.trace) := by
  intro hAdd
  letI := smallEtaleHasDerivedCategory X
  letI := smallEtaleHasDerivedCategory S
  letI := hAdd
  let A := (DerivedCategory.singleFunctor (Mod[X]) 0).obj V
  let H := (DerivedCategory.singleFunctor (Mod[X]) (-1)).obj D.line
  let E := inducedEtaleRingedToposMorphism f hS hX
  let K : CochainComplex (Mod[X]) ℤ :=
    (HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) 0).obj V
  have hKzero : ∀ i : ℤ, (i < (0 : ℤ) ∨ (0 : ℤ) < i) → IsZero (K.X i) := by
    intro i hi
    have hi0 : i ≠ 0 := by omega
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V i hi0
  have hKfree : ∀ i : ℤ, (0 : ℤ) ≤ i → i ≤ (0 : ℤ) →
      SheafOfModules.isFiniteLocallyFree (Oet[X]) (K.X i) := by
    intro i hi0 hi1
    have hi : i = 0 := by omega
    subst hi
    have hKX0 : K.X (0 : ℤ) = V :=
      HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) 0 V
    rw [hKX0]
    exact hV
  letI := derivedSheafMonoidalClosedData (Ring[X])
  letI := derivedSheafMonoidalClosedData (Ring[S])
  letI : (ringedToposTotalLeftPullback (Ring[S]) (Ring[X]) E).Braided :=
    pullback_symmetric_monoidal _ _ E
  let Eobj := DerivedCategory.Q.obj ((sheafCochainDual (Ring[X])).obj (op K))
  letI : ExactPairing Eobj A := by
    have hpair := derivedQExactPairingOfBoundedFiniteLocallyFree
      (Ring[X]) K (0 : ℤ) (0 : ℤ) hKzero hKfree
    simpa only [Eobj, A, K, DerivedCategory.Q_obj_single_obj] using hpair
  have hδ' : IsIso (HodgeAtoms.traceDualityMorphism
      (derivedPullbackDirectImageAdjunction (Ring[S]) (Ring[X]) E).derivedAdj
      (HodgeAtoms.Stack.traceEvalPair A H) D.trace) := by
    have hδ_eq : etaleNodalTraceDuality f hX hS A H D.trace =
        HodgeAtoms.traceDualityMorphism
          (derivedPullbackDirectImageAdjunction (Ring[S]) (Ring[X]) E).derivedAdj
          (HodgeAtoms.Stack.traceEvalPair A H) D.trace :=
      etaleNodalTraceDuality_eq_traceDualityMorphism f hX hS A H D.trace
    rw [hδ_eq] at hδ
    exact hδ
  have hbij := bijective_comp_traceDuality_iso
    (L := ringedToposTotalLeftPullback (Ring[S]) (Ring[X]) E)
    (R := unboundedTotalDirectImage E)
    (adj := (derivedPullbackDirectImageAdjunction (Ring[S]) (Ring[X]) E).derivedAdj)
    (X := A) (H := H) (E := Eobj) (tr := D.trace) hδ'
  simpa only [E, A, H] using hbij


end HodgeAtoms.Stack
