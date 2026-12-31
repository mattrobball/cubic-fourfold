module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial.novikov_to_bulk_single.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.blowup_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.second_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.clause_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical BigOperators MonObj AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open Nodes.«def».proper_numerical_curve_pushforward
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

local notation "Xt" => smoothCenterBlowupVariety X I r hr hcodim

local notation "Ebulk" => coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
  AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
  LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt

local notation "Rings" => blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db

local notation "Tc" => blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db

/-- For the blowup Laurent coefficient map `IsLaurentCoefficientMap.ofBlowup`, the first component
of `exponent d` is `(π_* d, 0)`, and only finitely many curve classes have both image weight
`≤ wt β` and Novikov degree `≤ W_max`. -/
theorem isLaurentCoefficientMap_ofBlowup_curve_wt_deg_finite
    (exponent : effectiveNumericalCurveClasses (Xt).structureMap →
      ((oneCycleGroup X.over.left ⧸
        (⨅ B : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom B).ker)) × (Fin 3 → ℤ)) × ℤ)
    (hl : ∀ d, (exponent d).1 ∈ (Tc).1)
    (y : effectiveNumericalCurveClasses (Xt).structureMap → _)
    (hy : ∀ d, HEq ((((Rings).2.2.2.2.2.2.2.1).1.hom).toRingHom.comp (Ebulk).2
      (actualZBulkCurveMonomial (Xt) AXt hAXt LXt φXt eXt hφXt hunitXt d)) (y d))
    (hcoeff_ne : ∀ d,
      letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
      letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.2.coefficient 0 (exponent d).2
        (coneBulkCoefficient (Tc).2.2.2 ⟨(exponent d).1, hl d⟩ (0, ∅) (y d)) ≠ 0)
    (β : (Tc).1) (W_max : ℤ) :
    {d : effectiveNumericalCurveClasses (Xt).structureMap |
      (∃ βd : (Tc).1, βd.1 = (exponent d).1 ∧
        (Tc).2.2.1 βd ≤ (Tc).2.2.1 β) ∧
      novikov_ring.actualNovikovGrading (Xt).over (TopologicalSpace.dim (Xt).over.left) d ≤ W_max}.Finite := by
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  have : IsProper (I.blowUpπ ≫ X.over.hom) := inferInstance
  have hexp_eq : ∀ d : effectiveNumericalCurveClasses (Xt).structureMap,
      (exponent d).1 = (properNumericalCurvePushforward I.blowUpπ
        (rfl : I.blowUpπ ≫ X.over.hom = I.blowUpπ ≫ X.over.hom) d.1, 0) := by
    intro d
    have hmem : (TauCeti.NovikovSeries.single d (1 : ℂ) :
        TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses (Xt).over.hom)
          (energyOnEffectiveNumericalClasses (Xt).over.hom AXt)) ∈
        novikovRing ℂ (Xt).over (TopologicalSpace.dim (Xt).over.left) AXt hAXt := by
      unfold novikovRing
      change (novikov_ring.actualNovikovGrading (Xt).over (TopologicalSpace.dim (Xt).over.left) ''
        (TauCeti.NovikovSeries.single d (1 : ℂ) :
          TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses (Xt).over.hom)
            (energyOnEffectiveNumericalClasses (Xt).over.hom AXt)).support).Finite
      refine (Set.finite_singleton
        (novikov_ring.actualNovikovGrading (Xt).over (TopologicalSpace.dim (Xt).over.left) d)).subset ?_
      rintro w ⟨f', hf', rfl⟩
      have hfd : f' = d := by
        by_contra hne
        exact (TauCeti.NovikovSeries.mem_support.mp hf')
          (TauCeti.NovikovSeries.coeff_single_of_ne hne (1 : ℂ))
      exact Set.mem_singleton_iff.mpr (congrArg _ hfd)
    let f : novikovRing ℂ (Xt).over (TopologicalSpace.dim (Xt).over.left) AXt hAXt := ⟨_, hmem⟩
    have hsingle := actualNovikovToBulk_hom_single (Xt) AXt hAXt LXt φXt eXt hφXt hunitXt d hmem
    have hFc_eq : (((Rings).2.2.2.2.2.2.2.1).1.hom
        ((Ebulk).2 ((actualNovikovToBulk (Xt) AXt hAXt LXt φXt eXt hφXt hunitXt).hom f))) =
        ((((Rings).2.2.2.2.2.2.2.1).1.hom).toRingHom.comp (Ebulk).2)
          (actualZBulkCurveMonomial (Xt) AXt hAXt LXt φXt eXt hφXt hunitXt d) := by
      rw [hsingle]; rfl
    have he := (coefficientExtensions_blowup_novikov_coefficient X I r hr hcodim g ω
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
  have nonneg : ∀ x : coefficientConeXt X I r hr hcodim g,
      0 ≤ (ℓXt.comp (coefficientConeXt X I r hr hcodim g).subtype) x :=
    coefficientWeightNonneg hℓXt
  obtain ⟨κ, _, hfinite, hdeg, _, hκ_val, _⟩ :=
    coefficientExtensions_snd_exists_substitution X I r hr hcodim g ω ℓX hℓX hiX
      ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt nonneg
  have hgen := equivariantCurveLattice_chamber_generators ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g
  have hdeg_g1 : (coefficientCurveLattice X I r hr hcodim g).1.2.2.2 (0, ![0, 1, -1]) =
      2 * ((r : ℤ) - 1) := hgen.2.1
  have hg1_ne : ((0, ![0, 1, -1]) : ((oneCycleGroup X.over.left ⧸
      (⨅ B : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom B).ker)) × (Fin 3 → ℤ))) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : ((oneCycleGroup X.over.left ⧸
      (⨅ B : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom B).ker)) × (Fin 3 → ℤ)) => v.2 1) h0
    simp at h1
  have hℓ_g1_pos : 0 < ℓXt (0, ![0, 1, -1]) := hℓXt (0, ![0, 1, -1]) hgen.2.2.2 hg1_ne
  have hwb := blowupTargetCompletion_weight_bounds ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  have hSM_fin : {βd : (Tc).1 | (Tc).2.2.1 βd ≤ (Tc).2.2.1 β}.Finite :=
    (hwb.2 ((Tc).2.2.1 β + 1)).subset fun βd (h : (Tc).2.2.1 βd ≤ (Tc).2.2.1 β) =>
      (lt_of_le_of_lt h (lt_add_one _) : (Tc).2.2.1 βd < (Tc).2.2.1 β + 1)
  let S_M : Finset (Tc).1 := hSM_fin.toFinset
  have hSM_ne : S_M.Nonempty :=
    ⟨β, (Set.Finite.mem_toFinset _).mpr (show (Tc).2.2.1 β ≤ (Tc).2.2.1 β from le_rfl)⟩
  let degL : ((oneCycleGroup X.over.left ⧸
      (⨅ B : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom B).ker)) × (Fin 3 → ℤ)) →+ ℤ :=
    (coefficientCurveLattice X I r hr hcodim g).1.2.2.2
  let B₁ : ℝ := (S_M.image fun βd => ℓXt βd.1).max' (Finset.image_nonempty.mpr hSM_ne)
  let D_min : ℤ := (S_M.image fun βd => degL βd.1).min' (Finset.image_nonempty.mpr hSM_ne)
  let B : ℝ := B₁ + max 0 (((W_max - D_min : ℤ) : ℝ) / (2 * ((r : ℝ) - 1))) * ℓXt (0, ![0, 1, -1])
  refine (hfinite B).subset ?_
  rintro d ⟨⟨βd, hβd, hwt⟩, hdeg_le⟩
  change ℓXt (κ d).1 ≤ B
  have hβd_mem : βd ∈ S_M := (Set.Finite.mem_toFinset _).mpr hwt
  have hβd_eq : βd.1 = (properNumericalCurvePushforward I.blowUpπ
      (rfl : I.blowUpπ ≫ X.over.hom = I.blowUpπ ≫ X.over.hom) d.1, (0 : Fin 3 → ℤ)) :=
    hβd.trans (hexp_eq d)
  let e_d : ℤ := degreeOnNumericalQuotient (Xt).over.hom g.ordinaryCartier.toInvertibleSheaf.dual d.1
  have hκ_split : (κ d).1 = βd.1 + (-e_d) • ((0, ![0, 1, -1]) : ((oneCycleGroup X.over.left ⧸
      (⨅ B : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom B).ker)) × (Fin 3 → ℤ))) := by
    rw [hκ_val d, hβd_eq]
    refine Prod.ext (by simp [zsmul_zero]) ?_
    funext a
    fin_cases a <;> simp [e_d]
  have hdeg_split : degL βd.1 + (-e_d) * (2 * ((r : ℤ) - 1)) =
      novikov_ring.actualNovikovGrading (Xt).over (TopologicalSpace.dim (Xt).over.left) d := by
    rw [← hdeg d]
    change degL βd.1 + (-e_d) * (2 * ((r : ℤ) - 1)) = degL (κ d).1
    rw [hκ_split, map_add, map_zsmul, zsmul_eq_mul, hdeg_g1, Int.cast_id]
  have hD_le : D_min ≤ degL βd.1 :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨βd, hβd_mem, rfl⟩)
  have hB1_ge : ℓXt βd.1 ≤ B₁ :=
    Finset.le_max' (S_M.image fun βd => ℓXt βd.1) (ℓXt βd.1)
      (Finset.mem_image.mpr ⟨βd, hβd_mem, rfl⟩)
  have hr2_pos : (0 : ℝ) < 2 * ((r : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have he_bound : ((-e_d : ℤ) : ℝ) ≤ ((W_max - D_min : ℤ) : ℝ) / (2 * ((r : ℝ) - 1)) := by
    rw [le_div_iff₀ hr2_pos]
    have hint : (-e_d) * (2 * ((r : ℤ) - 1)) ≤ W_max - D_min := by linarith
    have hreal : (((-e_d) * (2 * ((r : ℤ) - 1)) : ℤ) : ℝ) ≤ ((W_max - D_min : ℤ) : ℝ) := by
      exact_mod_cast hint
    push_cast at hreal ⊢
    exact hreal
  have hℓ_split : ℓXt (κ d).1 = ℓXt βd.1 + ((-e_d : ℤ) : ℝ) * ℓXt (0, ![0, 1, -1]) := by
    rw [hκ_split, map_add, map_zsmul, zsmul_eq_mul]
  rw [hℓ_split]
  have hmul_le : ((-e_d : ℤ) : ℝ) * ℓXt (0, ![0, 1, -1]) ≤
      max 0 (((W_max - D_min : ℤ) : ℝ) / (2 * ((r : ℝ) - 1))) * ℓXt (0, ![0, 1, -1]) :=
    mul_le_mul_of_nonneg_right (le_trans he_bound (le_max_right _ _)) (le_of_lt hℓ_g1_pos)
  dsimp only [B]
  linarith

end

end HodgeAtoms.BlowupCoefficientRings
