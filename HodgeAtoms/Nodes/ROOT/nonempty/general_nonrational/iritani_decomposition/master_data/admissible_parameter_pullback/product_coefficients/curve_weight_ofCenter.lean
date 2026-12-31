module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial.novikov_to_bulk_single.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.center_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical BigOperators MonObj AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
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
attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient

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
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (db : {a : ℕ // 0 < a} → ℕ)
  (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
  (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
  (eZ' : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eZ' i) a)
  (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint Z.over))))
  (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
  (hdZ : ∀ i, db (jZ i) = eZ' i)

local notation "Tc" => blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db

local notation "FcZ" => centerCoefficientExtensionHom X Z I eZ r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eZ' hφZ hunitZ
  db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt

/-- For the center Laurent coefficient map `IsLaurentCoefficientMap.ofCenter`, the first component
of `exponent d` is `(i_* d, 0)`, and only finitely many curve classes have image weight `≤ wt β`. -/
theorem isLaurentCoefficientMap_ofCenter_curve_wt_finite
    (exponent : effectiveNumericalCurveClasses Z.structureMap →
      ((oneCycleGroup X.over.left ⧸
        (⨅ B : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom B).ker)) × (Fin 3 → ℤ)) × ℤ)
    (hl : ∀ d, (exponent d).1 ∈ (Tc).1)
    (y : effectiveNumericalCurveClasses Z.structureMap → _)
    (hy : ∀ d, HEq (FcZ (actualZBulkCurveMonomial Z AZ hAZ LZ φZ eZ' hφZ hunitZ d)) (y d))
    (hcoeff_ne : ∀ d,
      letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
      letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 (exponent d).2
        (coneBulkCoefficient (Tc).2.2.2 ⟨(exponent d).1, hl d⟩ (0, ∅) (y d)) ≠ 0)
    (β : (Tc).1) :
    {d : effectiveNumericalCurveClasses Z.structureMap |
      ∃ βd : (Tc).1, βd.1 = (exponent d).1 ∧
        (Tc).2.2.1 βd ≤ (Tc).2.2.1 β}.Finite := by
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have : IsIso eZ.hom.left := by
    have : IsIso ((Over.forget _).map eZ.hom) := inferInstance
    exact this
  have : IsClosedImmersion (eZ.hom.left ≫ I.subschemeι) := inferInstance
  have : IsProper (eZ.hom.left ≫ I.subschemeι) := inferInstance
  have hbase : (eZ.hom.left ≫ I.subschemeι) ≫ X.over.hom = Z.over.hom := by
    rw [Category.assoc]; exact Over.w eZ.hom
  let push : effectiveNumericalCurveClasses Z.over.hom →
      (oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) :=
    fun δ => properNumericalCurvePushforward (eZ.hom.left ≫ I.subschemeι) hbase δ.1
  let lau : effectiveNumericalCurveClasses Z.over.hom → ℤ :=
    fun δ => ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r - 1 : ℕ) : ℤ)) *
      degreeOnNumericalQuotient Z.over.hom ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N) δ.1
  have hlau : ∀ δ : effectiveNumericalCurveClasses Z.over.hom,
      ((r : ℤ) - 1) * lau δ =
        (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) *
          degreeOnNumericalQuotient Z.over.hom
            ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N) δ.1 :=
    fun δ => sub_one_mul_ramificationStride r hr (by exact_mod_cast hr) _
  have hexp_eq : ∀ d : effectiveNumericalCurveClasses Z.structureMap,
      (exponent d).1 = ((numericalInclusionPushforward (eZ.hom.left ≫ I.subschemeι) hbase d).1, 0) := by
    intro d
    have hmem : (TauCeti.NovikovSeries.single d (1 : ℂ) :
        TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Z.over.hom)
          (energyOnEffectiveNumericalClasses Z.over.hom AZ)) ∈
        novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ := by
      unfold novikovRing
      change (novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) ''
        (TauCeti.NovikovSeries.single d (1 : ℂ) :
          TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Z.over.hom)
            (energyOnEffectiveNumericalClasses Z.over.hom AZ)).support).Finite
      refine (Set.finite_singleton
        (novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) d)).subset ?_
      rintro w ⟨f', hf', rfl⟩
      have hfd : f' = d := by
        by_contra hne
        exact (TauCeti.NovikovSeries.mem_support.mp hf')
          (TauCeti.NovikovSeries.coeff_single_of_ne hne (1 : ℂ))
      exact Set.mem_singleton_iff.mpr (congrArg _ hfd)
    let f : novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ := ⟨_, hmem⟩
    have hsingle := actualNovikovToBulk_hom_single Z AZ hAZ LZ φZ eZ' hφZ hunitZ d hmem
    have hFc_eq : FcZ ((actualNovikovToBulk Z AZ hAZ LZ φZ eZ' hφZ hunitZ).hom f) =
        FcZ (actualZBulkCurveMonomial Z AZ hAZ LZ φZ eZ' hφZ hunitZ d) :=
      congrArg FcZ hsingle
    have he := (centerCoefficientExtensionHom_novikov_coefficient X Z I eZ r hr hcodim g ω N hN
      ℓX hℓX ℓXt hℓXt db AZ hAZ LZ φZ eZ' hφZ hunitZ jZ hjZ hdZ push lau hbase
      (fun _ => rfl) hlau f (Tc) rfl (y d)
      ((heq_of_eq hFc_eq).trans (hy d))
      ⟨(exponent d).1, hl d⟩ (0, ∅) 0 (exponent d).2).2
    have hpush_eq : (exponent d).1 = (push d, 0) := by
      by_contra hneq
      apply hcoeff_ne d
      refine he.trans (finsum_eq_zero_of_forall_eq_zero fun δ => ?_)
      by_cases hδ : δ = d
      · subst hδ
        exact ite_eq_right fun h => hneq h.1
      · have h0 : f.val.coeff δ = 0 := TauCeti.NovikovSeries.coeff_single_of_ne hδ (1 : ℂ)
        rw [h0, ite_self]
    rw [hpush_eq]
    rfl
  have hwb := blowupTargetCompletion_weight_bounds ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  have hSM_fin : {βd : (Tc).1 | (Tc).2.2.1 βd ≤ (Tc).2.2.1 β}.Finite :=
    (hwb.2 ((Tc).2.2.1 β + 1)).subset fun βd (h : (Tc).2.2.1 βd ≤ (Tc).2.2.1 β) =>
      (lt_of_le_of_lt h (lt_add_one _) : (Tc).2.2.1 βd < (Tc).2.2.1 β + 1)
  have hfib_fin : ∀ βd : (Tc).1,
      {d : effectiveNumericalCurveClasses Z.structureMap |
        ((numericalInclusionPushforward (eZ.hom.left ≫ I.subschemeι) hbase d).1, (0 : Fin 3 → ℤ)) = βd.1}.Finite := by
    intro βd
    by_cases hex : ∃ βX : effectiveNumericalCurveClasses X.structureMap, βX.1 = βd.1.1
    · rcases hex with ⟨βX, hβX⟩
      refine (finitePushforwardFibers (eZ.hom.left ≫ I.subschemeι) hbase βX).subset fun d hd => ?_
      exact Subtype.ext ((congrArg Prod.fst hd).trans hβX.symm)
    · refine Set.finite_empty.subset fun d hd => ?_
      exact hex ⟨numericalInclusionPushforward (eZ.hom.left ≫ I.subschemeι) hbase d, congrArg Prod.fst hd⟩
  refine (hSM_fin.biUnion fun βd _ => hfib_fin βd).subset ?_
  rintro d ⟨βd, hβd, hwt⟩
  exact Set.mem_biUnion hwt ((hexp_eq d).symm.trans hβd.symm)

end

end HodgeAtoms.BlowupCoefficientRings
