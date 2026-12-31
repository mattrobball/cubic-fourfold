module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_numerical_detecting_family_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- For any proper scheme `Y` over a field `K` and any ample real divisor class `ω` on `Y`,
the ample curve energy `e_ω` is strictly positive on nonzero effective numerical curve classes
and has finite sublevel sets `{m : M_Y | e_ω(m) < B}` for every real `B`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite"]
theorem ampleCurveEnergy_pos_and_finite
    {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProper f]
    (ω : AmpleRealDivisorClass Y) :
    let MY := effectiveNumericalCurveClasses f
    (∀ m : MY, m ≠ 0 → 0 < ampleCurveEnergy f ω m.1) ∧
    (∀ B : ℝ, {m : MY | ampleCurveEnergy f ω m.1 < B}.Finite) := by
  classical
  intro MY
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  let Kinf : AddSubgroup (oneCycleGroup Y) :=
    ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y, (oneCyclePairing f L).ker
  let curveClass : {x : Y // Order.height x = 1} →
      oneCycleGroup Y ⧸ Kinf :=
    fun x => QuotientAddGroup.mk' Kinf ((curveEquivalence Y).symm (Finsupp.single x 1))
  have hclosure : effectiveNumericalCurveClasses f =
      AddSubmonoid.closure (Set.range curveClass) := by
    rw [effectiveNumericalCurveClasses_eq]
    rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClassesOverField_def]
    refine congrArg AddSubmonoid.closure ?_
    ext c
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨d, hheight, hd⟩ :=
        TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp x.property
      have hd' : d = 1 := Int.ofNat.inj hd
      have hx : Order.height x.val = 1 := by simpa [hd'] using hheight
      exact ⟨⟨x.val, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.val, TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr
        ⟨1, x.property, rfl⟩⟩, rfl⟩
  let i₀ : Fin ω.count := ⟨0, ω.count_pos⟩
  have hcoeff_pos : ∀ i : Fin ω.count, 0 < ω.coefficient i := ω.coefficient_pos
  have hnonneg : ∀ (i : Fin ω.count) (x : {x : Y // Order.height x = 1}),
      0 ≤ degreeOnNumericalQuotient f (ω.lineBundle i) (curveClass x) := by
    intro i x
    obtain ⟨m, hm⟩ := HodgeAtoms.exists_abs_degree_le_ample_degree f
      (ω.lineBundle i) (ω.lineBundle i) (ω.lineBundle_ample i)
    have hx := hm x
    change 0 ≤ oneCyclePairing f (ω.lineBundle i)
      ((curveEquivalence Y).symm (Finsupp.single x 1))
    by_contra h'
    have h := not_le.mp h'
    have h1 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h.le
    have h2 := abs_pos.mpr h.ne
    linarith
  obtain ⟨b, M, hM⟩ := exists_finite_numerical_detecting_family_general f (ω.lineBundle i₀) (ω.lineBundle_ample i₀)
  choose n hn using fun j => HodgeAtoms.exists_abs_degree_le_ample_degree f
    (ω.lineBundle i₀) (M j) (ω.lineBundle_ample i₀)
  have heff : ∀ β ∈ effectiveNumericalCurveClasses f,
      (∀ i, 0 ≤ degreeOnNumericalQuotient f (ω.lineBundle i) β) ∧
      ∀ j, |degreeOnNumericalQuotient f (M j) β| ≤ n j * degreeOnNumericalQuotient f (ω.lineBundle i₀) β := by
    intro β hβ
    rw [hclosure] at hβ
    induction hβ using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      exact ⟨fun i => hnonneg i x, fun j => hn j x⟩
    | zero => simp
    | add a c _ _ ha hc =>
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [map_add]
        exact add_nonneg (ha.1 i) (hc.1 i)
      · rw [map_add, map_add, mul_add]
        exact (abs_add_le _ _).trans (add_le_add (ha.2 j) (hc.2 j))
  have henergy_nonneg : ∀ β ∈ effectiveNumericalCurveClasses f, 0 ≤ ampleCurveEnergy f ω β := by
    intro β hβ
    have ha := (heff β hβ).1
    have hsum : ampleCurveEnergy f ω β =
        ∑ i : Fin ω.count, ω.coefficient i * ((degreeOnNumericalQuotient f (ω.lineBundle i) β : ℤ) : ℝ) := rfl
    rw [hsum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hcoeff_pos i).le (by exact_mod_cast ha i)
  have hgen_pos : ∀ (x : {x : Y // Order.height x = 1}), curveClass x ≠ 0 →
      0 < ampleCurveEnergy f ω (curveClass x) := by
    intro x hxne
    have hsum : ampleCurveEnergy f ω (curveClass x) =
        ∑ i : Fin ω.count, ω.coefficient i * ((degreeOnNumericalQuotient f (ω.lineBundle i) (curveClass x) : ℤ) : ℝ) := rfl
    have h0le : ∀ i, 0 ≤ degreeOnNumericalQuotient f (ω.lineBundle i) (curveClass x) := fun i => hnonneg i x
    have hcoeff_le : ω.coefficient i₀ * ((degreeOnNumericalQuotient f (ω.lineBundle i₀) (curveClass x) : ℤ) : ℝ) ≤
        ampleCurveEnergy f ω (curveClass x) := by
      rw [hsum]
      exact Finset.single_le_sum (f := fun i : Fin ω.count => ω.coefficient i * ((degreeOnNumericalQuotient f (ω.lineBundle i) (curveClass x) : ℤ) : ℝ))
        (fun i _ => mul_nonneg (hcoeff_pos i).le (by exact_mod_cast h0le i)) (Finset.mem_univ i₀)
    have hdeg_pos : 0 < degreeOnNumericalQuotient f (ω.lineBundle i₀) (curveClass x) := by
      by_contra hdeg
      have hdeg0 : degreeOnNumericalQuotient f (ω.lineBundle i₀) (curveClass x) = 0 := by
        have h1 : 0 ≤ degreeOnNumericalQuotient f (ω.lineBundle i₀) (curveClass x) := hnonneg i₀ x
        omega
      have hzero : curveClass x = 0 := by
        have hmem : (curveEquivalence Y).symm (Finsupp.single x 1) ∈ Kinf := by
          rw [AddSubgroup.mem_iInf]
          intro L
          have hpair_i0 : oneCyclePairing f (ω.lineBundle i₀) ((curveEquivalence Y).symm (Finsupp.single x 1)) = 0 := by
            have h1 : degreeOnNumericalQuotient f (ω.lineBundle i₀) (curveClass x) =
                oneCyclePairing f (ω.lineBundle i₀) ((curveEquivalence Y).symm (Finsupp.single x 1)) := rfl
            rw [hdeg0] at h1
            exact h1.symm
          obtain ⟨mL, hmL⟩ := HodgeAtoms.exists_abs_degree_le_ample_degree f (ω.lineBundle i₀) L (ω.lineBundle_ample i₀)
          have hxL := hmL x
          have hL0 : oneCyclePairing f L ((curveEquivalence Y).symm (Finsupp.single x 1)) = 0 := by
            have hbound : |oneCyclePairing f L ((curveEquivalence Y).symm (Finsupp.single x 1))| ≤ mL * 0 := by
              calc |oneCyclePairing f L ((curveEquivalence Y).symm (Finsupp.single x 1))|
                  ≤ mL * oneCyclePairing f (ω.lineBundle i₀) ((curveEquivalence Y).symm (Finsupp.single x 1)) := hxL
                _ = mL * 0 := by rw [hpair_i0]
                _ = 0 := mul_zero _
            have hbound0 : |oneCyclePairing f L ((curveEquivalence Y).symm (Finsupp.single x 1))| ≤ 0 := by simpa using hbound
            have h0 : |oneCyclePairing f L ((curveEquivalence Y).symm (Finsupp.single x 1))| = 0 := le_antisymm hbound0 (abs_nonneg _)
            exact abs_eq_zero.mp h0
          exact AddMonoidHom.mem_ker.mpr hL0
        exact (QuotientAddGroup.eq_zero_iff ((curveEquivalence Y).symm (Finsupp.single x 1))).mpr hmem
      exact hxne hzero
    have hpos_real : (0 : ℝ) < (degreeOnNumericalQuotient f (ω.lineBundle i₀) (curveClass x) : ℝ) := by exact_mod_cast hdeg_pos
    have hmul_pos : 0 < ω.coefficient i₀ * ((degreeOnNumericalQuotient f (ω.lineBundle i₀) (curveClass x) : ℤ) : ℝ) :=
      mul_pos (hcoeff_pos i₀) hpos_real
    linarith
  have hpos_aux : ∀ β ∈ effectiveNumericalCurveClasses f, β ≠ 0 → 0 < ampleCurveEnergy f ω β := by
    intro β hβ
    rw [hclosure] at hβ
    induction hβ using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      intro hxne
      exact hgen_pos x hxne
    | zero => simp
    | add a c ha_mem hc_mem ha hc =>
      intro hne
      have ha_mem' : a ∈ effectiveNumericalCurveClasses f := by rw [hclosure]; exact ha_mem
      have hc_mem' : c ∈ effectiveNumericalCurveClasses f := by rw [hclosure]; exact hc_mem
      have henergy_nonneg_a : 0 ≤ ampleCurveEnergy f ω a := henergy_nonneg a ha_mem'
      have henergy_nonneg_c : 0 ≤ ampleCurveEnergy f ω c := henergy_nonneg c hc_mem'
      have henergy_add : ampleCurveEnergy f ω (a + c) = ampleCurveEnergy f ω a + ampleCurveEnergy f ω c := map_add _ _ _
      by_cases ha0 : a = 0
      · have hcne : c ≠ 0 := fun h => hne (by rw [ha0, h, add_zero])
        have hpos_c := hc hcne
        rw [henergy_add, ha0]
        simp [hpos_c]
      · have hpos_a := ha ha0
        have hnonneg_c : 0 ≤ ampleCurveEnergy f ω c := henergy_nonneg_c
        calc (0 : ℝ) < ampleCurveEnergy f ω a := hpos_a
          _ ≤ ampleCurveEnergy f ω a + ampleCurveEnergy f ω c := le_add_of_nonneg_right hnonneg_c
          _ = ampleCurveEnergy f ω (a + c) := henergy_add.symm
  constructor
  · intro m hm
    have hpos : 0 < ampleCurveEnergy f ω (m.1 : oneCycleGroup Y ⧸ Kinf) := by
      have hmem : (m.1 : oneCycleGroup Y ⧸ Kinf) ∈ effectiveNumericalCurveClasses f := m.2
      have hmne : (m.1 : oneCycleGroup Y ⧸ Kinf) ≠ 0 := by
        intro h
        apply hm
        exact Subtype.ext h
      exact hpos_aux m.1 hmem hmne
    exact hpos
  · intro B
    suffices h : {m : MY | ampleCurveEnergy f ω m.1 ≤ B}.Finite by
      exact Set.Finite.subset h (fun m hm => Set.mem_setOf_eq.mpr (le_of_lt (Set.mem_setOf_eq.mp hm)))
    let T : ℤ := ⌊B / ω.coefficient i₀⌋
    have hbound : ∀ β : effectiveNumericalCurveClasses f, ampleCurveEnergy f ω β.1 ≤ B →
        degreeOnNumericalQuotient f (ω.lineBundle i₀) β.1 ≤ T := by
      intro β hβ
      refine Int.le_floor.mpr ?_
      rw [le_div_iff₀ (hcoeff_pos i₀)]
      have hsingle := Finset.single_le_sum
        (f := fun i : Fin ω.count => ω.coefficient i * ((degreeOnNumericalQuotient f (ω.lineBundle i) β.1 : ℤ) : ℝ))
        (fun i _ => mul_nonneg (hcoeff_pos i).le (by exact_mod_cast (heff β.1 β.2).1 i))
        (Finset.mem_univ i₀)
      calc ((degreeOnNumericalQuotient f (ω.lineBundle i₀) β.1 : ℤ) : ℝ) * ω.coefficient i₀
          = ω.coefficient i₀ * ((degreeOnNumericalQuotient f (ω.lineBundle i₀) β.1 : ℤ) : ℝ) := mul_comm _ _
        _ ≤ _ := hsingle
        _ = ampleCurveEnergy f ω β.1 := rfl
        _ ≤ B := hβ
    refine Set.Finite.of_injOn
      (f := fun (β : effectiveNumericalCurveClasses f) (j : Fin b) =>
        degreeOnNumericalQuotient f (M j) β.1)
      (t := Set.univ.pi fun j => Set.Icc (-((n j : ℤ) * T)) ((n j : ℤ) * T))
      ?_ ?_ (Set.Finite.pi fun _ => Set.finite_Icc _ _)
    · intro β hβ j _
      have h1 := (heff β.1 β.2).2 j
      have h2 := mul_le_mul_of_nonneg_left (hbound β hβ) (Int.natCast_nonneg (n j))
      exact abs_le.mp (h1.trans h2)
    · intro β _ γ _ h
      apply Subtype.ext
      have hsub : β.1 - γ.1 = 0 := by
        obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective Kinf (β.1 - γ.1)
        rw [← hz]
        refine (QuotientAddGroup.eq_zero_iff z).mpr ?_
        rw [AddSubgroup.mem_iInf]
        intro L
        refine hM z (fun j => ?_) L
        have hj := congrFun h j
        have h2 : degreeOnNumericalQuotient f (M j) (QuotientAddGroup.mk' Kinf z) = 0 := by
          rw [hz, map_sub, sub_eq_zero]
          exact hj
        exact h2
      exact sub_eq_zero.mp hsub

end HodgeAtoms.BlowupCoefficientRings
