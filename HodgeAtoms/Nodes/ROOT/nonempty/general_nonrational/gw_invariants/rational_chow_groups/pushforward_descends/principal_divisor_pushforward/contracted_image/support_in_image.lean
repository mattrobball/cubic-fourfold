module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.reduced_image_le_factor_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.support_in_image_factorization_iso
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.AlgebraicGeometry.Artinian

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `q = p ∘ i_W ∘ ν : W~ ⟶ Y`. If the reduced image `V` of `W` in `Y` does not have
dimension `k + 1`, then for every rational `k`-cycle `z` on the normalization `W~`, the cycle
`q_* z` has coefficient zero at every `k`-dimensional integral closed substack of `Y` other than
`V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.support_in_image"]
theorem pushforward_normalization_coeff_eq_zero_of_ne_image {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (k : ℤ) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (V : IntegralClosedSubstack Y)
    (hWs : IsDeligneMumford (W.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (hVs : IsDeligneMumford (V.W.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver Y) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver Y))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hfactor : IsProperMorphismDMStacks hWs hVs factor)
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hq : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩ hY
      (show ν.source.toOver ⟶ Y.toOver from
        (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W) ≫ p))
    (hVdim : V.dimension ≠ if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (z : rationalCycleGroupDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated ν.sourceWhole.isFiniteType k)
    (t : {T : IntegralClosedSubstack Y //
      T.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (ht : t.1 ≠ V) :
    cyclePushforward
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
      hY (show ν.source.toOver ⟶ Y.toOver from
        (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W) ≫ p)
      hq k z t = 0 := by
  classical
  have hk : 0 ≤ k := t.2.2
  have hleV : V.dimension ≤ WithBot.some (Int.toNat k : ℕ∞) := by
    have hVW := image_dimension_le W V factor hfactor hdense
    have h1 : (0 : ℤ) ≤ k + 1 := by omega
    rw [hW, if_pos h1] at hVW
    have hneV : V.dimension ≠ ((k + 1).toNat : WithBot ℕ∞) := by
      have h := hVdim
      rw [if_pos h1] at h
      exact h
    have hkk : (k + 1).toNat = k.toNat + 1 := by omega
    have hcast : ((k + 1).toNat : WithBot ℕ∞) =
        WithBot.some ((k.toNat + 1 : ℕ) : ℕ∞) := by
      rw [hkk]
      rfl
    rw [hcast] at hVW hneV
    have H : ∀ (d : WithBot ℕ∞),
        d ≤ WithBot.some ((k.toNat + 1 : ℕ) : ℕ∞) →
        d ≠ WithBot.some ((k.toNat + 1 : ℕ) : ℕ∞) →
        d ≤ WithBot.some (Int.toNat k : ℕ∞) := by
      intro d hdem hneD
      cases d
      · exact bot_le
      · rename_i n
        rw [WithBot.coe_le_coe] at hdem
        have hne' : n ≠ (((Int.toNat k) + 1 : ℕ) : ℕ∞) := by
          intro h'
          apply hneD
          exact congrArg WithBot.some h'
        have hcast1 : (((Int.toNat k) + 1 : ℕ) : ℕ∞) =
            (((Int.toNat k) : ℕ) : ℕ∞) + 1 := by norm_cast
        have hnlt : n < ((Int.toNat k : ℕ) : ℕ∞) + 1 := by
          rw [← hcast1]
          exact lt_of_le_of_ne hdem hne'
        have h1 : n ≤ ((Int.toNat k : ℕ) : ℕ∞) := Order.le_of_lt_add_one hnlt
        exact WithBot.coe_le_coe.mpr h1
    exact H V.dimension hVW hneV
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | single a c =>
    obtain ⟨V_D, r_D, d₀, hproper, hcommD, hdenseD, hCoarse, hEq, hZero⟩ :=
      cyclePushforward_single_spec
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ hY
        (show ν.source.toOver ⟶ Y.toOver from
          (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W) ≫ p)
        hq k a
    by_cases hV_D : V_D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · have h1 := hEq hV_D
      have hscale : (cyclePushforward
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩ hY
          (show ν.source.toOver ⟶ Y.toOver from
            (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W) ≫ p)
          hq k (Finsupp.single a c)) t =
          c * ((cyclePushforward
            ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
              ν.sourceWhole.isFiniteType⟩ hY
            (show ν.source.toOver ⟶ Y.toOver from
              (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W) ≫ p)
            hq k (Finsupp.single a 1)) t) := by
          rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hscale, h1]
      have hne : ⟨V_D, hV_D⟩ ≠ t := by
        intro hsub
        have hVT : V_D = t.1 := Subtype.ext_iff.mp hsub
        obtain ⟨e⟩ := hcomm
        have hle : V_D.W ≤ V.W := by
          refine reducedImage_le_of_factorTarget a.1
            (show ν.source.toOver ⟶ Y.toOver from
              (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
                ≫ p)
            V_D r_D hcommD hdenseD V
            ((show (a.1.W.toStackOver ν.source).toOver ⟶ (V.W.toStackOver Y).toOver from
              (show (a.1.W.toStackOver ν.source).toOver ⟶ (W.W.toStackOver X).toOver from
                (ClosedSubstack.inclusionOver ν.source a.1.W) ≫ ν.nu) ≫ factor)) ?_
          exact supportInImageFactorizationIso W V ν p factor
            ⟨e⟩
            a.1
        have hdim : V.dimension ≤ V_D.dimension := by
          rw [hV_D.1]
          exact hleV
        have hfinite : V.dimension < ⊤ :=
          lt_of_le_of_lt hleV (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top k.toNat))
        have hDV : V_D = V := closedSubstack_eq_of_le_of_dimension_le V_D V hle hfinite hdim
        exact ht (hVT.symm.trans hDV)
      rw [Finsupp.single_apply, if_neg hne, mul_zero]
    · have h0 := hZero hV_D
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, h0,
        Finsupp.zero_apply, smul_zero]

end HodgeAtoms.Stack
