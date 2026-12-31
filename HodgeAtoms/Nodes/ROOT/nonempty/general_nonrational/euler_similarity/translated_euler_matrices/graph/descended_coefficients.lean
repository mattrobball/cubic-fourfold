module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.transport_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.clause_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.center_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.base_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.blowup_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.transport

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

set_option cleanup.letToHave false in
/-- The three coefficient identities only require injective bulk labels.
We read off the coefficient of the image of a Novikov series before imposing
an ordering on the retained variables. -/
theorem descendedNovikovCoefficients_injective
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (_hgeom : g = masterDegenerationGeometryStandard gKir) :
  let hphi : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let Xt : Over Base := Over.mk (I.blowUpπ ≫ X.over.hom)
  let hXt : IsProper Xt.hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let phiPush := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.over.hom = Xt.hom)
  let excDegree := degreeOnNumericalQuotient Xt.hom g.ordinaryCartier.toInvertibleSheaf.dual
  let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
  letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let laurCoeff := (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2
  let sliceCoeff (f : 𝔸) (c : tc.1) mb (zDegree : ℕ) (aDegree : ℤ) : ℂ :=
    laurCoeff zDegree aDegree (coneBulkCoefficient tc.2.2.2 c mb (toCompletion f))
  let bcr := blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
  let eta := coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
  let FX : actualZBulkSeriesRing X AX hAX LX φX eX hφX hunitX →+* 𝔸 :=
    (((bcr.2.2.2.2.2.2.1).1.hom).toRingHom).comp eta.1
  let FXt : actualZBulkSeriesRing (X̃) AXt hAXt LXt φXt eXt hφXt hunitXt →+* 𝔸 :=
    (((bcr.2.2.2.2.2.2.2.1).1.hom).toRingHom).comp eta.2
  let FZ : actualZBulkSeriesRing Z AZ hAZ LZ φZ eC hφZ hunitZ →+* 𝔸 :=
    centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt
  let ιZ : Z.over ⟶ X.over := eZ.hom ≫ Over.homMk I.subschemeι rfl
  let hιZ : IsProper ιZ.left := by
    let : IsProper (ιZ.left ≫ X.over.hom) := by
      rw [show ιZ.left ≫ X.over.hom = Z.over.hom from Over.w ιZ]
      infer_instance
    exact IsProper.of_comp ιZ.left X.over.hom
  let centerPush := properNumericalCurvePushforward ιZ.left (Over.w ιZ)
  let rho := degreeOnNumericalQuotient Z.over.hom
    ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let stride : ℤ := (s : ℤ) / ((r - 1 : ℕ) : ℤ)
  let image {A : Type} (terms : A → ℂ)
      (push : A → (oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)))
      (laur : A → ℤ) (out : 𝔸) : Prop :=
    ∀ (c : tc.1)
      (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
        Finset {k : {a : ℕ // 0 < a} // Odd (db k)}) (m : ℕ) (k : ℤ),
      let summand (d : A) :=
        if c.val = (push d, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = laur d then terms d else 0
      (Function.support summand).Finite ∧ sliceCoeff out c mb m k = ∑ᶠ d, summand d
  (∀ f : novikovRing ℂ (X̃).over (TopologicalSpace.dim (X̃).over.left) AXt hAXt,
    image f.val.coeff (fun d => phiPush d.val) (fun d => (s : ℤ) * excDegree d.val)
      (FXt ((actualNovikovToBulk (X̃) AXt hAXt LXt φXt eXt hφXt hunitXt).hom f))) ∧
  (∀ f : novikovRing ℂ X.over (TopologicalSpace.dim X.over.left) AX hAX,
    image f.val.coeff (fun d => d.val) (fun _ => 0)
      (FX ((actualNovikovToBulk X AX hAX LX φX eX hφX hunitX).hom f))) ∧
  (∀ f : novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ,
    image f.val.coeff (fun d => centerPush d.val) (fun d => stride * rho d.val)
      (FZ ((actualNovikovToBulk Z AZ hAZ LZ φZ eC hφZ hunitZ).hom f))) := by
  have hphi : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  have hXt : IsProper (X̃).over.hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  have hιZ : IsProper (eZ.hom.left ≫ I.subschemeι) := by infer_instance
  have hbase : (eZ.hom.left ≫ I.subschemeι) ≫ X.over.hom = Z.over.hom := by
    rw [Category.assoc]
    exact Over.w eZ.hom
  refine ⟨fun f c mb m k => ?_, fun f c mb m k => ?_, fun f c mb m k => ?_⟩
  · have e := coefficientExtensions_blowup_novikov_coefficient X I r hr hcodim g ω ℓX hℓX hiX
      ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt f _
      (heq_algHom_comp_eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)
        (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.2.1.1.hom
        (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
        AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2
        ((actualNovikovToBulk (X̃) AXt hAXt LXt φXt eXt hφXt hunitXt).hom f)) c mb m k
    refine Eq.mp ?_ e
    clear e
    congr! (config := { closePre := true, closePost := false, preTransparency := .none,
                        transparency := .none, typeEqs := true, sameFun := true }) 12
    · rfl
    · exact congrFun (congrFun
        (laurentCompletionPresentation_coefficient_projection _).symm m) k
    · rfl
  · have e := coefficientExtensions_base_novikov_coefficient X I r hr hcodim g ω ℓX hℓX hiX
      ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt f _
      (heq_algHom_comp_eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)
        (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.1.1.hom
        (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
        AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).1
        ((actualNovikovToBulk X AX hAX LX φX eX hφX hunitX).hom f)) c mb m k
    refine Eq.mp ?_ e
    clear e
    congr! (config := { closePre := true, closePost := false, preTransparency := .none,
                        transparency := .none, typeEqs := true, sameFun := true }) 12
    · exact congrFun (congrFun
        (laurentCompletionPresentation_coefficient_projection _).symm m) k
  · have hιZ' : IsProper (eZ.hom ≫ Over.homMk I.subschemeι rfl : Z.over ⟶ X.over).left := hιZ
    have e := centerCoefficientExtensionHom_novikov_coefficient X Z I eZ r hr hcodim g ω N hN
      ℓX hℓX ℓXt hℓXt db AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
      (fun δ => properNumericalCurvePushforward (eZ.hom ≫ Over.homMk I.subschemeι rfl : Z.over ⟶ X.over).left
        (Over.w (eZ.hom ≫ Over.homMk I.subschemeι rfl : Z.over ⟶ X.over)) δ.val) _ hbase
      (fun _ => rfl) (fun _ => sub_one_mul_ramificationStride r hr _ _) f _ rfl
      _
      (heq_eqToIso_toAlgEquiv (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db) _) c mb m k
    refine Eq.mp ?_ e
    clear e
    congr! (config := { closePre := true, closePost := false, preTransparency := .none,
                        transparency := .none, typeEqs := true, sameFun := true }) 12

end

end HodgeAtoms
