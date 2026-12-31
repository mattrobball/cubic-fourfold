module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_degree_dichotomy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.stable_map_restrict_complex_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import Hironaka.AnalyticSpace.KSpace
import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Effective numerical curve classes and stable-map homology classes of bounded ample degree
form finite sets. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness"]
theorem boundedDegreeFiniteness
    (Y : SmoothProjectiveComplexVariety) (hP : IsGrothendieckProjective Y.structureMap)
    (d : ℕ) [SmoothOfRelativeDimension d Y.over.hom]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (E : ℝ) :
    ({α :
        Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses
          Y.structureMap |
      ((Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
        Y.structureMap A α.1 : ℤ) : ℝ) ≤ E}.Finite ∧
      ({β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over) |
        (∃ (S : Over (Spec (.of ℂ))) (hS : LocallyOfFiniteType S.hom)
            (n : ℕ) (_x : ComplexPoint S),
          (letI : LocallyOfFiniteType S.hom := hS;
            Nonempty (Stack.GenusZeroStableMap Y.over n β S))) ∧
        ((((TopCat.of (ComplexPoint Y.over)).integralKronecker 2
          (((TopCat.of (ComplexPoint Y.over)).integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass Y.over d
                A))))
          (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 β) : ℤ) : ℝ) ≤ E}.Finite)) := by
  refine ⟨?_, ?_⟩
  · let ω : Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.AmpleRealDivisorClass Y.scheme :=
      { count := 1
        count_pos := Nat.one_pos
        lineBundle := fun _ => A
        lineBundle_ample := fun _ => hA
        coefficient := fun _ => 1
        coefficient_pos := fun _ => zero_lt_one }
    refine (boundedAmpleEnergySupport Y hP ω E).subset ?_
    intro α hα
    simpa [ω, Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy] using hα
  · classical
    have hPoint : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    have hT := rationalCurveClassesFinite Y hP A hA E
    have hDich := rationalCurveDegreeDichotomy Y A hA
    dsimp only at hT hDich
    let T := hT.toFinset
    refine Set.Finite.subset (s := ⋃ k ∈ Set.Iic ⌊E⌋₊,
      Set.range (fun c : Fin k → T => ∑ i, ((c i : T) :
        AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))))
      ((Set.finite_Iic _).biUnion fun k _ => Set.finite_range _) ?_
    rintro β ⟨⟨S, hS, n, x, ⟨F⟩⟩, hβ⟩
    have := hS
    obtain ⟨Fx⟩ := stableMapRestrictComplexPoint Y n β S x F
    obtain ⟨V, hV, g, hcycle, hclass⟩ := stableMapPoint_normalizedComponentSums Y.over Fx
    let := hV
    have hpair := stableMapPointImageCycle_pairing Y.over d A Fx
    have : IsLocallyNoetherian (Spec (.of ℂ)) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    have : CompactSpace (Spec (.of ℂ)) := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    have : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left :=
      { toIsLocallyNoetherian :=
          LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
        toCompactSpace :=
          QuasiCompact.compactSpace_of_compactSpace
            (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) }
    let deg : V → ℤ := fun v =>
      Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        Y.structureMap A (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (g v).left)
    let cl : V → AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over) :=
      fun v => stableMapHomologyClass Y.over Unit (fun _ => Point.continuousMap (g v))
    have hdeg0 : ∀ v, 0 ≤ deg v := fun v => (hDich (g v)).1
    have hcl0 : ∀ v, deg v = 0 → cl v = 0 := fun v hv => (hDich (g v)).2 hv
    have hβsum : β = ∑ v, cl v := by
      rw [← hclass]
      simp [cl, stableMapHomologyClass]
    have hdegsum : ∑ v, deg v =         (((TopCat.of (ComplexPoint Y.over)).integralKronecker 2
          (((TopCat.of (ComplexPoint Y.over)).integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass Y.over d
                A))))
          (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 β)) := by
      rw [← hpair, hcycle, map_sum]
      rfl
    have hEsum : ((∑ v, deg v : ℤ) : ℝ) ≤ E := by rw [hdegsum]; exact hβ
    have hle : ∀ v, (deg v : ℝ) ≤ E := fun v =>
      le_trans (by exact_mod_cast Finset.single_le_sum (fun i _ => hdeg0 i) (Finset.mem_univ v))
        hEsum
    let V' : Finset V := Finset.univ.filter fun v => deg v ≠ 0
    have hcard : V'.card ≤ ⌊E⌋₊ := by
      have h1 : (V'.card : ℤ) ≤ ∑ v, deg v := by
        calc (V'.card : ℤ) = ∑ _v ∈ V', (1 : ℤ) := by simp
          _ ≤ ∑ v ∈ V', deg v := Finset.sum_le_sum fun v hv => by
              have := (Finset.mem_filter.mp hv).2
              have := hdeg0 v
              omega
          _ ≤ ∑ v, deg v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ => hdeg0 i
      have h2 : (V'.card : ℝ) ≤ E := le_trans (by exact_mod_cast h1) hEsum
      exact Nat.le_floor h2
    have hβV' : β = ∑ v ∈ V', cl v := by
      rw [hβsum]
      exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv =>
        hcl0 v (by simpa [V'] using hv)).symm
    have hmem : ∀ v, cl v ∈ T := fun v =>
      hT.mem_toFinset.mpr ⟨g v, hle v, rfl⟩
    refine Set.mem_biUnion (show V'.card ∈ Set.Iic ⌊E⌋₊ from hcard) ?_
    refine ⟨fun i => ⟨cl (V'.equivFin.symm i).1, hmem _⟩, ?_⟩
    rw [hβV', ← Finset.sum_coe_sort V' cl]
    exact Equiv.sum_comp V'.equivFin.symm (fun x : V' => cl x.1)

end HodgeAtoms
