module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.FundamentalClass
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open AlgebraicTopology.Singular

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator.normalized_additive_equivalence.punctured_real_relative_homology_integral_cyclic.one_dimensional_case.punctured_line_h0_kernel_cyclic.punctured_line_h0_components"]
public theorem puncturedLineH0Components :
    Nonempty (ZerothHomotopy ((puncturedPair ℝ 1).snd) ≃ Fin 2) := by
  let X := (puncturedPair ℝ 1).snd
  have hne : ∀ x : X, x.1 0 ≠ 0 := by
    intro x h0
    apply x.2
    ext i
    rw [Fin.eq_zero i]
    exact h0
  let pPos : X := ⟨fun _ => (1 : ℝ), fun h => one_ne_zero (congrFun h 0)⟩
  let pNeg : X := ⟨fun _ => (-1 : ℝ), fun h => by simpa using congrFun h 0⟩
  let toFin : X → Fin 2 := fun x => if 0 < x.1 0 then 0 else 1
  have htoFin : ∀ {x y : X}, Joined x y → toFin x = toFin y := by
    intro x y ⟨γ⟩
    let g : unitInterval → ℝ := fun t => (γ t).1 0
    have hg : Continuous g :=
      (continuous_apply (0 : Fin 1)).comp (continuous_subtypeVal.comp γ.continuous)
    have hgnz : ∀ t : unitInterval, g t ≠ 0 := fun t => hne (γ t)
    have hconn : IsConnected (Set.range g) := by
      rw [← Set.image_univ]
      exact isConnected_univ.image g hg.continuousOn
    have hg0 : g 0 = x.1 0 := by simp [g]
    have hg1 : g 1 = y.1 0 := by simp [g]
    by_cases hx : 0 < x.1 0
    · have hy : 0 < y.1 0 := by
        by_contra hny
        have hyle : y.1 0 ≤ 0 := le_of_not_gt hny
        have h0mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by
          rw [hg0, hg1]
          exact ⟨hyle, le_of_lt hx⟩
        have hsub : Set.Icc (g 1) (g 0) ⊆ Set.range g :=
          hconn.isPreconnected.Icc_subset ⟨1, rfl⟩ ⟨0, rfl⟩
        obtain ⟨t, ht⟩ := hsub h0mem
        exact hgnz t ht
      simp [toFin, hx, hy]
    · have hxlt : x.1 0 < 0 := lt_of_le_of_ne (le_of_not_gt hx) (hne x)
      have hny : ¬ 0 < y.1 0 := by
        intro hy
        have h0mem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := by
          rw [hg0, hg1]
          exact ⟨le_of_lt hxlt, le_of_lt hy⟩
        have hsub : Set.Icc (g 0) (g 1) ⊆ Set.range g :=
          hconn.isPreconnected.Icc_subset ⟨0, rfl⟩ ⟨1, rfl⟩
        obtain ⟨t, ht⟩ := hsub h0mem
        exact hgnz t ht
      simp [toFin, hx, hny]
  let f : ZerothHomotopy X → Fin 2 := ZerothHomotopy.lift toFin (fun _ _ p => htoFin ⟨p⟩)
  let g : Fin 2 → ZerothHomotopy X := fun i =>
    if i = 0 then ZerothHomotopy.mk pPos else ZerothHomotopy.mk pNeg
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · intro q
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    change g (toFin x) = ZerothHomotopy.mk x
    by_cases hx : 0 < x.1 0
    · simp only [toFin, hx, ↓reduceIte, g]
      apply ZerothHomotopy.sound
      refine ⟨⟨fun t => ⟨fun _ => (1 - (t : ℝ)) * 1 + (t : ℝ) * x.1 0, fun h => ?_⟩, ?_⟩, ?_, ?_⟩
      · have hval : (1 - (t : ℝ)) * 1 + (t : ℝ) * x.1 0 = 0 := congrFun h 0
        have hpos : 0 < (1 - (t : ℝ)) * 1 + (t : ℝ) * x.1 0 := by
          rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
          · rw [← ht0]; norm_num
          · nlinarith [t.2.2]
        linarith
      · exact (Continuous.subtype_mk (continuous_pi fun _ => by fun_prop) _)
      · apply Subtype.ext; ext i; simp [pPos]
      · apply Subtype.ext; ext i; rw [Fin.eq_zero i]; simp
    · have hxlt : x.1 0 < 0 := lt_of_le_of_ne (le_of_not_gt hx) (hne x)
      simp only [toFin, hx, ↓reduceIte, g, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      apply ZerothHomotopy.sound
      refine ⟨⟨fun t => ⟨fun _ => (1 - (t : ℝ)) * (-1) + (t : ℝ) * x.1 0, fun h => ?_⟩, ?_⟩, ?_, ?_⟩
      · have hval : (1 - (t : ℝ)) * (-1) + (t : ℝ) * x.1 0 = 0 := congrFun h 0
        have hneg : (1 - (t : ℝ)) * (-1) + (t : ℝ) * x.1 0 < 0 := by
          rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
          · rw [← ht0]; norm_num
          · nlinarith [t.2.2]
        linarith
      · exact (Continuous.subtype_mk (continuous_pi fun _ => by fun_prop) _)
      · apply Subtype.ext; ext i; simp [pNeg]
      · apply Subtype.ext; ext i; rw [Fin.eq_zero i]; simp
  · intro i
    fin_cases i
    · change toFin pPos = 0; simp [toFin, pPos]
    · change toFin pNeg = 1; simp [toFin, pNeg]
