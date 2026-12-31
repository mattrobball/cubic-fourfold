module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.proper_dm_stack_chow_smooth_projective_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.c1_push
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_twisting
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.cotangent_curve_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.moving_mark_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.curve_chow_fibre_scalar

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

/-- The new marking's cotangent line is `ω_q(Σ D_i)`, of degree `n - 2` on every fibre of the
forgetful morphism `q`: for every `α ∈ CH_k(M_{0,n}(Y, β))_ℚ`,
`q_*(ψ_0 ∩ q^*α) = (n - 2) α`. -/
@[blueprint "new_marking_cotangent_degree"]
theorem newMarkingCotangentDegree
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
      (flat : IsFlatMorphismDMStacks q.left) (pure : IsPureRelativeDimensionDMStacks q.left 1)
      (proper : IsProperMorphismDMStacks hM' hM q) (k : ℤ) (α : rationalChowGroup M.X k),
      chowProperPushforward ℂ k hM' hM q proper
          (cast (congrArg (fun l : ℤ => rationalChowGroup M'.X l)
              (show k + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = k by omega))
            (stableMapPsiPower Y (n + 1) β 0 1 (k + ((1 : ℕ) : ℤ))
              (rationalChowFlatPullback hM' hM q flat 1 pure k α))) =
        ((n : ℚ) - 2) • α := by
  intro M M' q hM hM' flat pure proper k α
  by_cases hk : k < 0
  · exact (rationalChowGroup_subsingleton_of_neg M.X k hk).elim _ _
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hk)
  obtain ⟨m, c, T, hInt, hNoeth, hProj, hSmooth, f, t, ht, ha⟩ :=
    properDMStackChow_smoothProjective_generators M hM
      (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2 d α
  rw [ha, cast_eq_rationalChowReindex (show (d : ℤ) + ↑(1 : ℕ) - ↑(1 : ℕ) = d by omega), map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let _ := hInt i
  let _ := hNoeth i
  let _ := hProj i
  let _ := hSmooth i
  rw [map_smul, map_smul, map_smul, map_smul, smul_comm ((n : ℚ) - 2)]
  apply congrArg (fun z => c i • z)
  obtain ⟨A, π, L, η, hA, hπ, sq, ⟨θ⟩, hη, e, r, hb, hs, h0, hd⟩ :=
    cotangentCurveSquare Y n β hStable (T i) (f i)
  let C : Over (Spec (.of ℂ)) := Over.mk (A.curve.toBase ≫ (T i).hom)
  let _ : PrestableFamily A.curve.toBase := A.curve.prestableFamily
  let _ : SyntomicOfRelativeDimension 1 A.curve.toBase := PrestableFamily.syntomic _
  let _ : IsProper C.hom := inferInstanceAs (IsProper (A.curve.toBase ≫ (T i).hom))
  have hX := schemeStackOver_dm_ft C
  have hZ := schemeStackOver_dm_ft (T i)
  have hπf : IsFlatMorphismDMStacks π.left := by
    rw [hπ]; exact schemeStackMap_isFlatMorphismDMStacks
  have hπd : IsPureRelativeDimensionDMStacks π.left 1 := by
    rw [hπ]; exact schemeStackMap_isPureRelativeDimensionDMStacks
  have hC := schemeStackOver_isProper C
  have hπp := properDMStack_hom_isProper hX hZ hC π
  have hL := properDMStack_hom_isProper hX hM' hC L
  have hf := properDMStack_hom_isProper hZ hM (schemeStackOver_isProper (T i)) (f i)
  have hbc := LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian
    hZ hM hM' hX (f i) hf q flat 1 pure π hπf hπd L hL sq d) (t i)
  simp only [LinearMap.comp_apply] at hbc
  obtain ⟨B, rank, inv, iso, cmp⟩ := psiLineSchemeComparison Y n β C hX hM' L η hη
  have deg := movingMarkFibreDegree Y n (T i) A hA η.obj.of.obj η.obj.of.property
    e r hb hs h0 hd
  have scalar := curveChowFibreScalar (T i) d n A.curve hA _ ((n : ℤ) - 2) deg
    hX hZ π hπ hπf hπd hπp B rank inv iso (t i) (ht i)
  let D := stableMapPsiPowerCotangentModule Y (n + 1) β hM'.1
    (chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM'.1) 0
  have hD := stableMapPsiPowerCotangentModule_isInvertible Y (n + 1) β hM'.1
    (chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM'.1) 0
  rw [hbc, stableMapPsiPower_eq.{0,0} Y (n + 1) β hM'.1, firstChernChowOperationIter_one_lof,
    firstChern_push_of_iso hX hM' L hL D hD _ inv cmp,
    ← chowProperPushforward_reindex hX hM' L hL (show (d : ℤ) + ↑(1 : ℕ) - 1 = d by omega)]
  let u : StackOver.Hom ⟨schemeStack C.left, schemeStackMap C.hom⟩ M :=
    CategoryStruct.comp (X := StackOver.toOver ⟨schemeStack C.left, schemeStackMap C.hom⟩)
      (Y := StackOver.toOver ⟨schemeStack (T i).left, schemeStackMap (T i).hom⟩)
      (Z := M.toOver) π (f i)
  have hu := properDMStack_hom_isProper hX hM hC u
  have hcomp := (chowProperPushforward_comp_eq_of_iso hX hM' hM L q u hL proper hu
    ⟨θ.symm⟩ d).symm.trans
    (chowProperPushforward_comp_eq_of_iso hX hZ hM π (f i) u hπp hf hu ⟨Iso.refl _⟩ d)
  have hp := LinearMap.congr_fun hcomp
    (rationalChowReindex (show (d : ℤ) + 1 - 1 = d by omega)
      (@firstChernChowOperation ℂ _ _ hX (stackFiniteLocallyFree_toEtale B) inv
        ((d : ℤ) + 1) (rationalChowFlatPullback hX hZ π hπf 1 hπd d (t i))))
  simp only [LinearMap.comp_apply] at hp
  refine hp.trans ?_
  rw [scalar, map_smul]
  norm_num

end HodgeAtoms.Stack
