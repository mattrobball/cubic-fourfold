module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial.novikov_to_bulk_single.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.base_clause

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical BigOperators MonObj AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] novikovRing zBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice
attribute [local irreducible] coefficientExtensions blowupTargetCompletion blowupLaurent coneBulkCoefficient

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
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
  (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
  (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
  (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
  (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
  (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
  (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint X.over))))
  (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
  (hdegreeX : ∀ i, db (jX i) = eX i)
  (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of
      (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
  (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
  (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
  (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
  (hdegreeXt : ∀ i, db (jXt i) = eXt i)

local notation "Ebulk" => coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
  AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
  LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt

local notation "Rings" => blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db

local notation "Tc" => blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db

/-- For the base Laurent coefficient map `IsLaurentCoefficientMap.ofX`, the exponent of each curve
class `d` has first coordinate `(d.1, 0)`, and only finitely many curve classes have image weight
`≤ wt β`. -/
theorem isLaurentCoefficientMap_ofX_curve_wt_finite
    (exponent : effectiveNumericalCurveClasses X.structureMap →
      ((oneCycleGroup X.over.left ⧸
        (⨅ B : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom B).ker)) × (Fin 3 → ℤ)) × ℤ)
    (hl : ∀ d, (exponent d).1 ∈ (Tc).1)
    (y : effectiveNumericalCurveClasses X.structureMap → _)
    (hy : ∀ d, HEq ((((Rings).2.2.2.2.2.2.1).1.hom).toRingHom.comp (Ebulk).1
      (actualZBulkCurveMonomial X AX hAX LX φX eX hφX hunitX d)) (y d))
    (hcoeff_ne : ∀ d,
      letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
      letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.2.coefficient 0 (exponent d).2
        (coneBulkCoefficient (Tc).2.2.2 ⟨(exponent d).1, hl d⟩ (0, ∅) (y d)) ≠ 0) :
    (∀ d, (exponent d).1 = (d.1, 0)) ∧
    (∀ β : (Tc).1,
      {d : effectiveNumericalCurveClasses X.structureMap |
        ∃ βd : (Tc).1, βd.1 = (exponent d).1 ∧
          (Tc).2.2.1 βd ≤ (Tc).2.2.1 β}.Finite) := by
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have hexp_eq : ∀ d : effectiveNumericalCurveClasses X.structureMap, (exponent d).1 = (d.1, 0) := by
    intro d
    have hmem : (TauCeti.NovikovSeries.single d (1 : ℂ) :
        TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses X.over.hom)
          (energyOnEffectiveNumericalClasses X.over.hom AX)) ∈
        novikovRing ℂ X.over (TopologicalSpace.dim X.over.left) AX hAX := by
      unfold novikovRing
      change (novikov_ring.actualNovikovGrading X.over (TopologicalSpace.dim X.over.left) ''
        (TauCeti.NovikovSeries.single d (1 : ℂ) :
          TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses X.over.hom)
            (energyOnEffectiveNumericalClasses X.over.hom AX)).support).Finite
      refine (Set.finite_singleton
        (novikov_ring.actualNovikovGrading X.over (TopologicalSpace.dim X.over.left) d)).subset ?_
      rintro w ⟨f', hf', rfl⟩
      have hfd : f' = d := by
        by_contra hne
        exact (TauCeti.NovikovSeries.mem_support.mp hf')
          (TauCeti.NovikovSeries.coeff_single_of_ne hne (1 : ℂ))
      exact Set.mem_singleton_iff.mpr (congrArg _ hfd)
    let f : novikovRing ℂ X.over (TopologicalSpace.dim X.over.left) AX hAX := ⟨_, hmem⟩
    have hsingle := actualNovikovToBulk_hom_single X AX hAX LX φX eX hφX hunitX d hmem
    have hFc_eq : (((Rings).2.2.2.2.2.2.1).1.hom
        ((Ebulk).1 ((actualNovikovToBulk X AX hAX LX φX eX hφX hunitX).hom f))) =
        ((((Rings).2.2.2.2.2.2.1).1.hom).toRingHom.comp (Ebulk).1)
          (actualZBulkCurveMonomial X AX hAX LX φX eX hφX hunitX d) := by
      rw [hsingle]; rfl
    have he := (coefficientExtensions_base_novikov_coefficient X I r hr hcodim g ω
      ℓX hℓX hiX ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt f (y d)
      ((heq_of_eq hFc_eq).trans (hy d))
      ⟨(exponent d).1, hl d⟩ (0, ∅) 0 (exponent d).2).2
    by_contra hneq
    apply hcoeff_ne d
    refine he.trans (finsum_eq_zero_of_forall_eq_zero fun δ => ?_)
    by_cases hδ : δ = d
    · subst hδ
      exact ite_eq_right fun h => hneq h.1
    · have h0 : f.val.coeff δ = 0 := TauCeti.NovikovSeries.coeff_single_of_ne hδ (1 : ℂ)
      rw [h0, ite_self]
  refine ⟨hexp_eq, fun β => ?_⟩
  have hwb := blowupTargetCompletion_weight_bounds ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  have hSM_fin : {βd : (Tc).1 | (Tc).2.2.1 βd ≤ (Tc).2.2.1 β}.Finite :=
    (hwb.2 ((Tc).2.2.1 β + 1)).subset fun βd (h : (Tc).2.2.1 βd ≤ (Tc).2.2.1 β) =>
      (lt_of_le_of_lt h (lt_add_one _) : (Tc).2.2.1 βd < (Tc).2.2.1 β + 1)
  have hval_fin : (Subtype.val '' {βd : (Tc).1 | (Tc).2.2.1 βd ≤ (Tc).2.2.1 β}).Finite :=
    hSM_fin.image Subtype.val
  refine (hval_fin.preimage (f := fun d : effectiveNumericalCurveClasses X.structureMap => (d.1, (0 : Fin 3 → ℤ))) ?_).subset ?_
  · intro d₁ _ d₂ _ h
    exact Subtype.ext (congrArg Prod.fst h)
  · rintro d ⟨βd, hβd, hwt⟩
    exact ⟨βd, hwt, hβd.trans (hexp_eq d)⟩

end

end HodgeAtoms.BlowupCoefficientRings
