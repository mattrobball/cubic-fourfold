module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_witness_atlas_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The fundamental rational Chow class of an integral closed substack of dimension `k`
(`0 ≤ k`) is the image of the singleton generator at that integral substack under the rational
Chow quotient comparison: its fundamental cycle is the single integral cycle with
coefficient `1`. -/
theorem closedSubstackFundamentalChowClass_eq_quotient_single
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (I : IntegralSubstack.IntegralClosedSubstack X) (k : ℤ)
    (hI : I.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) :
    closedSubstackFundamentalChowClass X hX I.W k =
      (rationalChowQuotientComparison X hX k).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨I, hI⟩ (1 : ℚ))) := by
  classical
  let idx : {W : IntegralSubstack.IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} := ⟨I, hI⟩
  let α := (closedSubstackFundamentalCycle_existsUnique X hX I.W k).exists.choose
  have hα : IsClosedSubstackFundamentalCycle X hX I.W k α :=
    (closedSubstackFundamentalCycle_existsUnique X hX I.W k).exists.choose_spec
  have hsingle : IsClosedSubstackFundamentalCycle X hX I.W k
      (Finsupp.single idx (1 : ℚ)) := by
    intro Z
    dsimp only [IsClosedSubstackFundamentalCycle]
    by_cases hmax : Z.1.W ≤ I.W ∧
        ∀ Y : IntegralSubstack.IntegralClosedSubstack X,
          Y.W ≤ I.W → Z.1.W ≤ Y.W → Y.W ≤ Z.1.W
    · refine ⟨?_, ?_⟩
      · intro _
        constructor
        · exact closedSubstack_witnessAtlas_exists hX I.W Z.1 hmax.1 hmax.2
        · intro A hA p z hpe hps hz
          have hW : Z.1.W = I.W :=
            le_antisymm hmax.1 (hmax.2 I le_rfl hmax.1)
          have hZI : Z.1 = I := integralClosedSubstack_eq_of_W_eq hW
          have hZidx : Z = idx := Subtype.ext hZI
          subst Z
          haveI : IsReduced A := I.etaleAtlases_reduced A p hpe hps
          have hzMax : IsMax z :=
            (Stacks.AlgebraicGeometry.mem_genericPoints_iff_isMax A z).mp hz.1
          have hlen : Module.length (A.presheaf.stalk z) (A.presheaf.stalk z) = 1 :=
            Stacks.AlgebraicGeometry.length_stalk_eq_one_of_isMax hzMax
          calc
            Finsupp.single idx (1 : ℚ) idx = 1 := by simp
            _ = ((SchemeFundamentalCyclePreparation.genericComponentLengthCycle A z : ℤ) : ℚ) := by
              rw [SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply A z hz.1,
                hlen]
              norm_num
      · intro hnot
        exact False.elim (hnot hmax)
    · refine ⟨?_, ?_⟩
      · intro h
        exact False.elim (hmax h)
      · intro _
        have hZneq : Z ≠ idx := by
          intro hZ
          apply hmax
          cases hZ
          exact ⟨le_rfl, fun _ hY _ => hY⟩
        simp [idx, Finsupp.single_apply, hZneq, Ne.symm hZneq]
  have hEq : α = Finsupp.single idx (1 : ℚ) :=
    (closedSubstackFundamentalCycle_existsUnique X hX I.W k).unique hα hsingle
  exact congrArg
    (fun c => (rationalChowQuotientComparison X hX k).exists.choose
      (Submodule.Quotient.mk c)) hEq

end HodgeAtoms.Stack
