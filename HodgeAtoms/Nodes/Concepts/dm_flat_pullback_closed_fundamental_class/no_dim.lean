module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_witness_atlas_exists
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.component_correspondence
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.atlas_multiplicity_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback takes the fundamental class of a closed DM substack
to the fundamental class of its scheme-theoretic inverse image, in every degree and
with no purity hypothesis on the substack. This is
`dmFlatPullbackClosedFundamentalClass` with its unused dimension hypothesis removed:
the proof there never uses `dim`. -/
theorem dmFlatPullbackClosedFundamentalClassWithoutDim {k : Type u} [Field k]
    {X Y : StackOver (Spec (CommRingCat.of k))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (flat : IsFlatMorphismDMStacks f.left) (r : ℕ)
    (pure : IsPureRelativeDimensionDMStacks f.left r) (Z : ClosedSubstack Y.X) (n : ℤ) :
    rationalChowFlatPullback hX hY f flat r pure n
        (closedSubstackFundamentalChowClass Y hY Z n) =
      closedSubstackFundamentalChowClass X hX (Z.inverseImage f.left) (n + (r : ℤ)) := by
  classical
  let αY := (closedSubstackFundamentalCycle_existsUnique Y hY Z n).exists.choose
  have hαY : IsClosedSubstackFundamentalCycle Y hY Z n αY :=
    (closedSubstackFundamentalCycle_existsUnique Y hY Z n).exists.choose_spec
  let αX := (closedSubstackFundamentalCycle_existsUnique X hX (Z.inverseImage f.left)
    (n + (r : ℤ))).exists.choose
  have hαX : IsClosedSubstackFundamentalCycle X hX (Z.inverseImage f.left) (n + (r : ℤ)) αX :=
    (closedSubstackFundamentalCycle_existsUnique X hX (Z.inverseImage f.left)
      (n + (r : ℤ))).exists.choose_spec
  let pullCyc := flatPullbackCycleMap hX hY f flat r pure
    (flat_pullback_dimension_over_field k hX hY f flat r pure) n
  have hCycle : pullCyc αY = αX := by
    have hFund : IsClosedSubstackFundamentalCycle X hX (Z.inverseImage f.left) (n + (r : ℤ))
        (pullCyc αY) := by
      intro W
      dsimp [IsClosedSubstackFundamentalCycle]
      have hEval : (pullCyc αY) W =
          ∑ V ∈ αY.support, αY V *
            flatPullbackBasisCycle hX hY f flat r pure n V.1 V.2.1 V.2.2
              (flat_pullback_dimension_over_field k hX hY f flat r pure n V.1 V.2.1 V.2.2) W := by
        change (Finsupp.linearCombination ℚ
            (fun V => flatPullbackBasisCycle hX hY f flat r pure n V.1 V.2.1 V.2.2
              (flat_pullback_dimension_over_field k hX hY f flat r pure n V.1 V.2.1 V.2.2))
            αY) W = _
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply']
        refine Finset.sum_congr rfl fun V _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
      have hBasisCoeff : ∀ (V : {V : IntegralClosedSubstack Y //
            V.dimension = WithBot.some (Int.toNat n : ℕ∞) ∧ 0 ≤ n}),
          (∀ hComp : IsInverseImageComponent f V.1 W.1,
            flatPullbackBasisCycle hX hY f flat r pure n V.1 V.2.1 V.2.2
              (flat_pullback_dimension_over_field k hX hY f flat r pure n V.1 V.2.1 V.2.2) W =
              Classical.choose (inverse_image_length_exists hX hY f V.1 W.1 hComp)) ∧
          (¬ IsInverseImageComponent f V.1 W.1 →
            flatPullbackBasisCycle hX hY f flat r pure n V.1 V.2.1 V.2.2
              (flat_pullback_dimension_over_field k hX hY f flat r pure n V.1 V.2.1 V.2.2) W = 0) := by
        intro V
        let I := {U : IntegralClosedSubstack X // IsInverseImageComponent f V.1 U}
        let _ : Finite I := inverse_image_components_finite hX hY f flat V.1
        let _ : Fintype I := Fintype.ofFinite I
        have hDef : flatPullbackBasisCycle hX hY f flat r pure n V.1 V.2.1 V.2.2
            (flat_pullback_dimension_over_field k hX hY f flat r pure n V.1 V.2.1 V.2.2) W =
            ∑ U : I, Finsupp.single
              ⟨U.1, flat_pullback_dimension_over_field k hX hY f flat r pure n V.1 V.2.1 V.2.2
                U.1 U.2, add_nonneg V.2.2 (Int.natCast_nonneg r)⟩
              (Classical.choose (inverse_image_length_exists hX hY f V.1 U.1 U.2)) W := by
          unfold flatPullbackBasisCycle
          rw [Finset.sum_apply']
        rw [hDef]
        constructor
        · intro hComp
          let U0 : I := ⟨W.1, hComp⟩
          rw [Finset.sum_eq_single U0]
          · have hEq : (⟨U0.1, flat_pullback_dimension_over_field k hX hY f flat r pure n V.1
                V.2.1 V.2.2 U0.1 U0.2, add_nonneg V.2.2 (Int.natCast_nonneg r)⟩ :
                {U : IntegralClosedSubstack X //
                  U.dimension = WithBot.some (Int.toNat (n + (r : ℤ)) : ℕ∞) ∧ 0 ≤ n + (r : ℤ)}) =
                W := Subtype.ext rfl
            rw [hEq, Finsupp.single_eq_same]
          · intro U _ hne
            apply Finsupp.single_eq_of_ne
            intro hEq
            exact hne (Subtype.ext (congrArg Subtype.val hEq).symm)
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ U0))
        · intro hNotComp
          refine Finset.sum_eq_zero fun U _ => ?_
          apply Finsupp.single_eq_of_ne
          intro hEq
          have hVal : U.1 = W.1 := (congrArg Subtype.val hEq).symm
          exact hNotComp (hVal ▸ U.2)
      constructor
      · intro hMax
        refine ⟨closedSubstack_witnessAtlas_exists hX (Z.inverseImage f.left) W.1 hMax.1 hMax.2, ?_⟩
        intro A hA p a hpe hps hLie
        obtain ⟨hn_nonneg, V₀, hV₀_Z, hV₀_max, hV₀_dim, hCompV₀, hV₀_uniq⟩ :=
          (dmFlatPullback_componentCorrespondence hX hY f flat r pure Z n W.1 W.2.1 W.2.2).2 hMax
        let V₀' : {V : IntegralClosedSubstack Y //
            V.dimension = WithBot.some (Int.toNat n : ℕ∞) ∧ 0 ≤ n} := ⟨V₀, hV₀_dim, hn_nonneg⟩
        let m : ℚ := Classical.choose (inverse_image_length_exists hX hY f V₀ W.1 hCompV₀)
        have hm : HasFlatPullbackLength f V₀ W.1 m :=
          Classical.choose_spec (inverse_image_length_exists hX hY f V₀ W.1 hCompV₀)
        have hSumEq : (pullCyc αY) W = αY V₀' * m := by
          rw [hEval]
          by_cases hMem : V₀' ∈ αY.support
          · rw [Finset.sum_eq_single V₀']
            · rw [(hBasisCoeff V₀').1 hCompV₀]
            · intro V _ hne
              have hVnot : ¬ IsInverseImageComponent f V.1 W.1 := fun hComp =>
                hne (Subtype.ext (hV₀_uniq V.1 hComp))
              rw [(hBasisCoeff V).2 hVnot, mul_zero]
            · intro hnot
              exact False.elim (hnot hMem)
          · have hZero : αY V₀' = 0 := Finsupp.notMem_support_iff.mp hMem
            rw [hZero, zero_mul]
            refine Finset.sum_eq_zero fun V hV => ?_
            have hne : V ≠ V₀' := fun hEq => hMem (hEq ▸ hV)
            have hVnot : ¬ IsInverseImageComponent f V.1 W.1 := fun hComp =>
              hne (Subtype.ext (hV₀_uniq V.1 hComp))
            rw [(hBasisCoeff V).2 hVnot, mul_zero]
        rw [hSumEq]
        exact dmFlatPullback_atlasMultiplicityProduct hX hY f flat Z n αY hαY V₀ hV₀_dim hn_nonneg
          hV₀_Z hV₀_max W.1 hMax.1 hMax.2 hCompV₀ m hm A hA p a hpe hps hLie.1 hLie.2
      · intro hNotMax
        rw [hEval]
        refine Finset.sum_eq_zero fun V hV => ?_
        have hVnot : ¬ IsInverseImageComponent f V.1 W.1 := by
          intro hComp
          have hVnz : αY V ≠ 0 := Finsupp.mem_support_iff.mp hV
          have hVmax : V.1.W ≤ Z ∧
              ∀ V' : IntegralClosedSubstack Y, V'.W ≤ Z → V.1.W ≤ V'.W → V'.W ≤ V.1.W := by
            by_contra hVnotMax
            exact hVnz ((hαY V).2 hVnotMax)
          exact hNotMax ((dmFlatPullback_componentCorrespondence hX hY f flat r pure Z n W.1
            W.2.1 W.2.2).1 V.1 hVmax.1 hVmax.2 hComp)
        rw [(hBasisCoeff V).2 hVnot, mul_zero]
    exact (closedSubstackFundamentalCycle_existsUnique X hX (Z.inverseImage f.left)
      (n + (r : ℤ))).unique hFund hαX
  let eY := (rationalChowQuotientComparison Y hY n).exists.choose
  let eX := (rationalChowQuotientComparison X hX (n + (r : ℤ))).exists.choose
  change eX.toLinearMap
      (FlatPullback k hX hY f flat r pure n
        (eY.symm.toLinearMap (eY (Submodule.Quotient.mk αY)))) =
    eX (Submodule.Quotient.mk αX)
  have hCancel : eY.symm.toLinearMap (eY (Submodule.Quotient.mk αY)) =
      Submodule.Quotient.mk αY := eY.symm_apply_apply _
  rw [hCancel]
  have hMapQ : FlatPullback k hX hY f flat r pure n (Submodule.Quotient.mk αY) =
      Submodule.Quotient.mk (pullCyc αY) := by
    rw [FlatPullback_mkQ]
    exact Submodule.mapQ_apply _ _ _ _
  rw [hMapQ, hCycle]
  rfl

end HodgeAtoms.Stack
