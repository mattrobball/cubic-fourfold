module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.numerical_detecting_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

@[expose] public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

/-- On the effective numerical curve monoid, an ample real divisor has finite
energy sublevel sets. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support"]
theorem HodgeAtoms.boundedAmpleEnergySupport
    (V : SmoothProjectiveComplexVariety) (hP : IsGrothendieckProjective V.structureMap)
    (ω : AmpleRealDivisorClass V.scheme) (E : ℝ) :
    {β : effectiveNumericalCurveClasses V.structureMap | ampleCurveEnergy V.structureMap ω β.1 ≤ E}.Finite := by
  classical
  obtain ⟨b, M, hM⟩ := HodgeAtoms.exists_finite_numerical_detecting_family V
  let i₀ : Fin ω.count := ⟨0, ω.count_pos⟩
  choose n hn using fun j => HodgeAtoms.exists_abs_degree_le_ample_degree V.structureMap
    (ω.lineBundle i₀) (M j) (ω.lineBundle_ample i₀)
  let K := ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme,
    (cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L).ker
  let curveClass : {x : V.scheme // Order.height x = 1} →
      cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V.scheme ⧸ K :=
    fun x => QuotientAddGroup.mk' K
      ((cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence
        V.scheme).symm (Finsupp.single x 1))
  have hnonneg : ∀ (i : Fin ω.count) (x : {x : V.scheme // Order.height x = 1}),
      0 ≤ degreeOnNumericalQuotient V.structureMap (ω.lineBundle i) (curveClass x) := by
    intro i x
    obtain ⟨m, hm⟩ := HodgeAtoms.exists_abs_degree_le_ample_degree V.structureMap
      (ω.lineBundle i) (ω.lineBundle i) (ω.lineBundle_ample i)
    have hx := hm x
    change 0 ≤ cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap
      (ω.lineBundle i)
      ((cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence
        V.scheme).symm (Finsupp.single x 1))
    by_contra h'
    have h := not_le.mp h'
    have h1 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h.le
    have h2 := abs_pos.mpr h.ne
    linarith
  have hclosure : effectiveNumericalCurveClasses V.structureMap =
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
  have heff : ∀ β ∈ effectiveNumericalCurveClasses V.structureMap,
      (∀ i, 0 ≤ degreeOnNumericalQuotient V.structureMap (ω.lineBundle i) β) ∧
      ∀ j, |degreeOnNumericalQuotient V.structureMap (M j) β| ≤
        n j * degreeOnNumericalQuotient V.structureMap (ω.lineBundle i₀) β := by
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
  let T : ℤ := ⌊E / ω.coefficient i₀⌋
  have hbound : ∀ β : effectiveNumericalCurveClasses V.structureMap,
      ampleCurveEnergy V.structureMap ω β.1 ≤ E →
        degreeOnNumericalQuotient V.structureMap (ω.lineBundle i₀) β.1 ≤ T := by
    intro β hβ
    refine Int.le_floor.mpr ?_
    rw [le_div_iff₀ (ω.coefficient_pos i₀)]
    have hsingle := Finset.single_le_sum
      (f := fun i : Fin ω.count => ω.coefficient i *
        ((degreeOnNumericalQuotient V.structureMap (ω.lineBundle i) β.1 : ℤ) : ℝ))
      (fun i _ => mul_nonneg (ω.coefficient_pos i).le
        (by exact_mod_cast (heff β.1 β.2).1 i))
      (Finset.mem_univ i₀)
    calc ((degreeOnNumericalQuotient V.structureMap (ω.lineBundle i₀) β.1 : ℤ) : ℝ) *
          ω.coefficient i₀
        = ω.coefficient i₀ *
          ((degreeOnNumericalQuotient V.structureMap (ω.lineBundle i₀) β.1 : ℤ) : ℝ) :=
          mul_comm _ _
      _ ≤ _ := hsingle
      _ = ampleCurveEnergy V.structureMap ω β.1 := rfl
      _ ≤ E := hβ
  refine Set.Finite.of_injOn
    (f := fun (β : effectiveNumericalCurveClasses V.structureMap) (j : Fin b) =>
      degreeOnNumericalQuotient V.structureMap (M j) β.1)
    (t := Set.univ.pi fun j => Set.Icc (-((n j : ℤ) * T)) ((n j : ℤ) * T))
    ?_ ?_ (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · intro β hβ j _
    have h1 := (heff β.1 β.2).2 j
    have h2 := mul_le_mul_of_nonneg_left (hbound β hβ) (Int.natCast_nonneg (n j))
    exact abs_le.mp (h1.trans h2)
  · intro β _ γ _ h
    apply Subtype.ext
    have hsub : β.1 - γ.1 = 0 := by
      obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective K (β.1 - γ.1)
      rw [← hz]
      refine (QuotientAddGroup.eq_zero_iff z).mpr ?_
      rw [AddSubgroup.mem_iInf]
      intro L
      refine hM z (fun j => ?_) L
      have hj := congrFun h j
      have h2 : degreeOnNumericalQuotient V.structureMap (M j) (QuotientAddGroup.mk' K z) = 0 := by
        rw [hz, map_sub, sub_eq_zero]
        exact hj
      exact h2
    exact sub_eq_zero.mp hsub
