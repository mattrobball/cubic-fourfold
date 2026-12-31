module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.energy_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

namespace HodgeAtoms

open scoped Classical

/-- The set of graph shapes (arity, centre class, label allocation and attached
degrees) whose pushed-forward degree equation at `d₀` holds and whose zero-degree
indices all lie in the image of the label allocation is finite. -/
theorem bigJFixed_graph_shape_finite (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left] (m₀ : ℕ)
    (d₀ : effectiveNumericalCurveClasses Y.structureMap) :
    {g : Σ s : ℕ, effectiveNumericalCurveClasses F.structureMap × (Fin m₀ → Fin s) ×
        (Fin s → effectiveNumericalCurveClasses Y.structureMap) |
      numericalInclusionPushforward i.left (Over.w i) g.2.1 + ∑ k, g.2.2.2 k = d₀ ∧
        ∀ k, g.2.2.2 k = 0 → ∃ a, g.2.2.1 a = k}.Finite := by
  let _ : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  let _ : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) :=
    smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨H, hH⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  set E := energyOnEffectiveNumericalClasses Y.structureMap H with hEdef
  have hE_nonneg : ∀ a, 0 ≤ E a := by
    intro a
    rw [hEdef]
    exact (ampleEnergy_nonneg_and_finite Y.structureMap H hH).1 a
  have hE_pos : ∀ a, a ≠ 0 → 0 < E a := by
    intro a ha
    rw [hEdef]
    exact positiveEnergyOnEffectiveNumericalClasses Y H
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) hH a ha
  have hE_one : ∀ a, a ≠ 0 → 1 ≤ E a := by
    intro a ha
    have hpos := hE_pos a ha
    rw [hEdef, energyOnEffectiveNumericalClasses_apply Y.structureMap H a] at hpos ⊢
    have hint : (0 : ℤ) < degreeOnNumericalQuotient Y.structureMap H a.1 := by
      exact_mod_cast hpos
    exact_mod_cast (show (1 : ℤ) ≤ degreeOnNumericalQuotient Y.structureMap H a.1 by omega)
  have hTfin : {a | E a < E d₀ + 1}.Finite := by
    rw [hEdef]
    exact (ampleEnergy_nonneg_and_finite Y.structureMap H hH).2 _
  have hEfin : {e : effectiveNumericalCurveClasses F.structureMap |
      numericalInclusionPushforward i.left (Over.w i) e ∈
        {a | E a < E d₀ + 1}}.Finite := by
    refine Set.Finite.subset
      (s := ⋃ β ∈ {a | E a < E d₀ + 1},
        {e | numericalInclusionPushforward i.left (Over.w i) e = β}) ?_ ?_
    · refine Set.Finite.biUnion hTfin ?_
      intro β _
      exact finitePushforwardFibers i.left (Over.w i) β
    · intro e he
      exact Set.mem_biUnion he rfl
  set B := (degreeOnNumericalQuotient Y.structureMap H d₀.1).toNat with hBdef
  have hB : (B : ℝ) = E d₀ := by
    have hnonneg : (0 : ℤ) ≤ degreeOnNumericalQuotient Y.structureMap H d₀.1 := by
      have h := hE_nonneg d₀
      rw [hEdef, energyOnEffectiveNumericalClasses_apply Y.structureMap H d₀] at h
      exact_mod_cast h
    rw [hEdef, energyOnEffectiveNumericalClasses_apply Y.structureMap H d₀, hBdef]
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  have hsigma_fin : ((↑(Finset.range (m₀ + B + 1)) : Set ℕ).sigma
      (fun s => {p : effectiveNumericalCurveClasses F.structureMap × (Fin m₀ → Fin s) ×
          (Fin s → effectiveNumericalCurveClasses Y.structureMap) |
        p.1 ∈ {e | numericalInclusionPushforward i.left (Over.w i) e ∈
          {a | E a < E d₀ + 1}} ∧ ∀ k, p.2.2 k ∈ {a | E a < E d₀ + 1}})).Finite := by
    refine Set.Finite.sigma (Finset.finite_toSet _) ?_
    intro s _
    refine Set.Finite.subset
      (s := {e | numericalInclusionPushforward i.left (Over.w i) e ∈
          {a | E a < E d₀ + 1}} ×ˢ Set.univ ×ˢ
        Set.pi Set.univ (fun _ => {a | E a < E d₀ + 1})) ?_ ?_
    · refine Set.Finite.prod hEfin (Set.Finite.prod Set.finite_univ ?_)
      exact Set.Finite.pi (fun _ => hTfin)
    · intro p hp
      exact ⟨hp.1, trivial, fun k _ => hp.2 k⟩
  refine Set.Finite.subset hsigma_fin ?_
  intro g hg
  obtain ⟨s, e, σ, d⟩ := g
  obtain ⟨hdeg, hzero⟩ := hg
  have hEeq : E (numericalInclusionPushforward i.left (Over.w i) e) +
      ∑ k, E (d k) = E d₀ := by
    have h := congrArg (fun a => E a) hdeg
    simpa only [map_add, map_sum] using h
  have hdT : ∀ k, d k ∈ {a | E a < E d₀ + 1} := by
    intro k
    have hle : E (d k) ≤ ∑ j, E (d j) :=
      Finset.single_le_sum (fun j _ => hE_nonneg (d j)) (Finset.mem_univ k)
    show E (d k) < E d₀ + 1
    linarith [hE_nonneg (numericalInclusionPushforward i.left (Over.w i) e)]
  have heT : numericalInclusionPushforward i.left (Over.w i) e ∈
      {a | E a < E d₀ + 1} := by
    show E (numericalInclusionPushforward i.left (Over.w i) e) < E d₀ + 1
    have hsum : 0 ≤ ∑ k, E (d k) :=
      Finset.sum_nonneg (fun k _ => hE_nonneg (d k))
    linarith
  have hs_le : s ≤ m₀ + B := by
    have hcard : (Finset.univ.filter (fun k => d k ≠ 0)).card +
        (Finset.univ.filter (fun k => d k = 0)).card = s := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin s))) (p := fun k => d k ≠ 0)
      simp only [ne_eq, not_not, Finset.card_fin] at h
      exact h
    have hOut : (Finset.univ.filter (fun k => d k ≠ 0)).card ≤ B := by
      have h1 : ((Finset.univ.filter (fun k => d k ≠ 0)).card : ℝ) ≤
          ∑ k ∈ Finset.univ.filter (fun k => d k ≠ 0), E (d k) := by
        have hle : ∀ k ∈ Finset.univ.filter (fun k => d k ≠ 0), (1 : ℝ) ≤ E (d k) := by
          intro k hk
          rw [Finset.mem_filter] at hk
          exact hE_one (d k) hk.2
        calc ((Finset.univ.filter (fun k => d k ≠ 0)).card : ℝ)
            = ∑ k ∈ Finset.univ.filter (fun k => d k ≠ 0), (1 : ℝ) := by simp
          _ ≤ ∑ k ∈ Finset.univ.filter (fun k => d k ≠ 0), E (d k) :=
            Finset.sum_le_sum hle
      have h2 : ∑ k ∈ Finset.univ.filter (fun k => d k ≠ 0), E (d k) ≤
          ∑ k, E (d k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k _ _ => hE_nonneg (d k))
      have h3 : ((Finset.univ.filter (fun k => d k ≠ 0)).card : ℝ) ≤ (B : ℝ) := by
        rw [hB]
        linarith [hE_nonneg (numericalInclusionPushforward i.left (Over.w i) e)]
      exact_mod_cast h3
    have hZero : (Finset.univ.filter (fun k => d k = 0)).card ≤ m₀ := by
      have hsub : Finset.univ.filter (fun k => d k = 0) ⊆
          Finset.univ.image σ := by
        intro k hk
        rw [Finset.mem_filter] at hk
        obtain ⟨a, ha⟩ := hzero k hk.2
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
      calc (Finset.univ.filter (fun k => d k = 0)).card
          ≤ (Finset.univ.image σ).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin m₀)).card := Finset.card_image_le
        _ = m₀ := Finset.card_fin m₀
    omega
  refine Set.mk_mem_sigma ?_ ?_
  · simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · exact ⟨heT, hdT⟩

end HodgeAtoms
