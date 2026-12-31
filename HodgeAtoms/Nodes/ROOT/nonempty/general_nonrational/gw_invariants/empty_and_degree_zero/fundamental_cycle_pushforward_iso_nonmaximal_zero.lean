module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "closedSubstackFundamentalCycle_pushforward_nonmaximal_zero"]
theorem closedSubstackFundamentalCycle_pushforward_nonmaximal_zero
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (he : IsProperMorphismDMStacks hX hY e)
    (hIso : e.left.IsFiberwiseEquiv) (k : ℤ)
    (α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k)
    (hα : IsClosedSubstackFundamentalCycle X hX
      ((top_isClosedSubstack X.X).choose) k α)
    (Z : {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    ¬ (Z.1.W ≤ (top_isClosedSubstack Y.X).choose ∧
      ∀ V : IntegralClosedSubstack Y,
        V.W ≤ (top_isClosedSubstack Y.X).choose → Z.1.W ≤ V.W →
          V.W ≤ Z.1.W) →
      (cyclePushforward hX hY e he k α) Z = 0 := by
  classical
  intro hnotmax
  -- Express `cyclePushforward ... α` as a sum over generators in `α.support`.
  have hsum :
      (cyclePushforward hX hY e he k α) Z =
        ∑ w ∈ α.support, α w * (cyclePushforward hX hY e he k (Finsupp.single w 1)) Z := by
    have hα_eq : α = α.sum (fun w c => c • Finsupp.single w 1) := by
      ext x
      simp
    conv_lhs => rw [hα_eq]
    rw [Finsupp.sum, map_sum]
    simp_rw [map_smul]
    simp [smul_eq_mul]
  rw [hsum]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hαw : α w ≠ 0 := Finsupp.mem_support_iff.mp hw
  -- Since `α w ≠ 0`, `w.1` must be maximal in `top_X`.
  have hw_max :
      w.1.W ≤ (top_isClosedSubstack X.X).choose ∧
        ∀ U : IntegralClosedSubstack X,
          U.W ≤ (top_isClosedSubstack X.X).choose → w.1.W ≤ U.W → U.W ≤ w.1.W := by
    by_contra hnot
    exact hαw ((hα w).2 hnot)
  -- Unpack the value of `cyclePushforward` on the generator `Finsupp.single w 1`.
  obtain ⟨V, r, d, _hr_prop, hcomm, _hdense, _hdeg, hpush_eq, hpush_zero⟩ :=
    cyclePushforward_single_spec hX hY e he k w
  by_cases hVdim : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
  · rw [hpush_eq hVdim, Finsupp.single_apply]
    split_ifs with hVZ
    · exfalso
      have hV_eq : V = Z.1 := congrArg Subtype.val hVZ
      rw [← hV_eq] at hnotmax
      -- Every closed substack of `Y.X` is `≤ top_Y`, so `V` fails maximality via some `V'`.
      have hle_topY : ∀ W : ClosedSubstack Y.X, W ≤ (top_isClosedSubstack Y.X).choose := by
        intro W
        apply ClosedSubstack.le_iff.mpr
        intro T x _
        rw [(top_isClosedSubstack Y.X).choose_spec]
        trivial
      have hle_topX : ∀ W : ClosedSubstack X.X, W ≤ (top_isClosedSubstack X.X).choose := by
        intro W
        apply ClosedSubstack.le_iff.mpr
        intro T x _
        rw [(top_isClosedSubstack X.X).choose_spec]
        trivial
      have hex_V' : ∃ V' : IntegralClosedSubstack Y, V.W ≤ V'.W ∧ ¬ (V'.W ≤ V.W) := by
        by_contra hno
        push Not at hno
        exact hnotmax ⟨hle_topY V.W, fun V' _ hle => hno V' hle⟩
      obtain ⟨V', hVV', hnotV'V⟩ := hex_V'
      -- Construct continuous mutual-inverse point maps `f : |X| → |Y|` and `g : |Y| → |X|`.
      let _ : ∀ b, (e.left.app b).toFunctor.IsEquivalence := fun b =>
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hIso _
      let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e.left
      obtain ⟨f, hf_cont, hf_mk⟩ := exists_continuous_points_map_mk e.left
      obtain ⟨g, hg_cont, hg_mk⟩ := exists_continuous_points_map_mk eqv.inv
      have hgf : ∀ x : dmFiniteTypeProperStacks.points X.X, g (f x) = x := by
        intro x
        induction x using Quot.ind with
        | mk a =>
          have h1 := hf_mk ⟨a.S, a.isSpecOfField, a.x⟩
          have h2 := hg_mk ⟨a.S, a.isSpecOfField, (e.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩
          change g (f (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) = Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩
          rw [h1, h2]
          refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
          have happ : eqv.inv.app ⟨Opposite.op a.S⟩ =
              (e.left.app ⟨Opposite.op a.S⟩).toFunctor.inv.toCatHom :=
            Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app e.left ⟨Opposite.op a.S⟩
          have hiso : (eqv.inv.app ⟨Opposite.op a.S⟩).toFunctor.obj
              ((e.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x) ≅ a.x := by
            rw [happ]
            exact ((e.left.app ⟨Opposite.op a.S⟩).toFunctor.asEquivalence.unitIso.app a.x).symm
          exact (X.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso hiso
      have hfg : ∀ y : dmFiniteTypeProperStacks.points Y.X, f (g y) = y := by
        intro y
        induction y using Quot.ind with
        | mk b =>
          have h1 := hg_mk ⟨b.S, b.isSpecOfField, b.x⟩
          have h2 := hf_mk ⟨b.S, b.isSpecOfField, (eqv.inv.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x⟩
          change f (g (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩)) = Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩
          rw [h1, h2]
          refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
          have happ : eqv.inv.app ⟨Opposite.op b.S⟩ =
              (e.left.app ⟨Opposite.op b.S⟩).toFunctor.inv.toCatHom :=
            Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app e.left ⟨Opposite.op b.S⟩
          have hiso : (e.left.app ⟨Opposite.op b.S⟩).toFunctor.obj
              ((eqv.inv.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x) ≅ b.x := by
            rw [happ]
            exact (e.left.app ⟨Opposite.op b.S⟩).toFunctor.asEquivalence.counitIso.app b.x
          exact (Y.X.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso hiso
      -- Pull back the closed irreducible point space of `V'` along `f` to `|X|`.
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
        dmFiniteTypeProperStacks.pointsTopology X.X
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
        dmFiniteTypeProperStacks.pointsTopology Y.X
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V'.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology V'.W.toStack
      obtain ⟨iV', hiV', hiV'_mk⟩ := V'.W.exists_isClosedEmbedding_points
      let S : Set (dmFiniteTypeProperStacks.points Y.X) := Set.range iV'
      have hS_closed : IsClosed S := hiV'.isClosed_range
      have hS_irr : IsIrreducible S := by
        let _ : IrreducibleSpace (dmFiniteTypeProperStacks.points V'.W.toStack) := V'.irreducible
        have h1 := (IrreducibleSpace.isIrreducible_univ
          (dmFiniteTypeProperStacks.points V'.W.toStack)).image iV' hiV'.continuous.continuousOn
        simpa [S, Set.image_univ] using h1
      let T : Set (dmFiniteTypeProperStacks.points X.X) := f ⁻¹' S
      have hT_eq : T = g '' S := by
        ext x
        constructor
        · intro hx
          exact ⟨f x, hx, hgf x⟩
        · rintro ⟨y, hy, rfl⟩
          change f (g y) ∈ S
          rwa [hfg y]
      have hT_closed : IsClosed T :=
        @IsClosed.preimage _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
          (dmFiniteTypeProperStacks.pointsTopology Y.X) f hf_cont S hS_closed
      have hT_irr : IsIrreducible T := by
        rw [hT_eq]
        exact @IsIrreducible.image _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
          (dmFiniteTypeProperStacks.pointsTopology X.X) S hS_irr g
          (@Continuous.continuousOn _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
            (dmFiniteTypeProperStacks.pointsTopology X.X) g S hg_cont)
      -- Realize `T` as an integral closed substack `U'` of `X`.
      obtain ⟨U', hU'⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX T
        hT_closed hT_irr
      -- Show `w.1.W ≤ U'.W`.
      obtain ⟨isoComm⟩ := hcomm
      have hw_r_pt : ∀ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
          f (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) =
            (show dmFiniteTypeProperStacks.points Y.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField,
                ((r.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x).obj⟩) := by
        intro a
        refine (hf_mk ⟨a.S, a.isSpecOfField, a.x.obj⟩).trans ?_
        refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        let m : (e.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x.obj ⟶
            ((r.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x).obj :=
          (isoComm.inv.as.app ⟨Opposite.op a.S⟩).toNatTrans.app a.x
        have hm := (Y.X.isGroupoid a.S).all_isIso m
        exact (Y.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso
          (@asIso _ _ _ _ m hm)
      have hwU' : w.1.W ≤ U'.W := by
        apply ClosedSubstack.le_iff.mpr
        intro T' x hx
        refine IntegralClosedSubstack.map_mem_of_fieldPoints w.1 (w.1.W.inclusionOver X).left U'.W
          (fun a => ?_) T' ⟨x, hx⟩
        refine (hU' ⟨a.S, a.isSpecOfField, a.x.obj⟩).2 ?_
        change f (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ S
        rw [hw_r_pt a]
        have hmemV' : V'.W.objects.prop ⟨Opposite.op a.S⟩
            ((r.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x).obj :=
          (ClosedSubstack.le_iff.mp hVV') ⟨Opposite.op a.S⟩ _
            ((r.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x).property
        refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField,
          ⟨((r.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x).obj, hmemV'⟩⟩, ?_⟩
        exact hiV'_mk ⟨a.S, a.isSpecOfField,
          ⟨((r.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x).obj, hmemV'⟩⟩
      -- By maximality of `w.1` in `top_X`, `U'.W ≤ w.1.W`.
      have hU'w : U'.W ≤ w.1.W := hw_max.2 U' (hle_topX U'.W) hwU'
      -- Deduce `V'.W ≤ V.W`, contradicting `hnotV'V`.
      apply hnotV'V
      apply ClosedSubstack.le_iff.mpr
      intro T' y hy
      refine IntegralClosedSubstack.map_mem_of_fieldPoints V' (V'.W.inclusionOver Y).left V.W
        (fun b => ?_) T' ⟨y, hy⟩
      let x0 := (eqv.inv.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x.obj
      have hfx0 : f (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, x0⟩) =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) :=
        (congrArg f (hg_mk ⟨b.S, b.isSpecOfField, b.x.obj⟩).symm).trans (hfg _)
      have hx0_in_T : (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, x0⟩) ∈ T := by
        change f (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, x0⟩) ∈ S
        rw [hfx0]
        refine ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩, ?_⟩
        exact hiV'_mk b
      have hx0_U' : U'.W.objects.prop ⟨Opposite.op b.S⟩ x0 :=
        (hU' ⟨b.S, b.isSpecOfField, x0⟩).2 hx0_in_T
      have hx0_w : w.1.W.objects.prop ⟨Opposite.op b.S⟩ x0 :=
        (ClosedSubstack.le_iff.mp hU'w) ⟨Opposite.op b.S⟩ x0 hx0_U'
      let a0 : StackFieldPoint w.1.W.toStack.toSchPseudofunctor :=
        ⟨b.S, b.isSpecOfField, ⟨x0, hx0_w⟩⟩
      have hpt_eq : (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField,
            ((r.left.app ⟨Opposite.op b.S⟩).toFunctor.obj a0.x).obj⟩) :=
        hfx0.symm.trans (hw_r_pt a0)
      exact ClosedSubstack.mem_of_points_eq V.W
        ⟨b.S, b.isSpecOfField, b.x.obj⟩
        ⟨b.S, b.isSpecOfField, ((r.left.app ⟨Opposite.op b.S⟩).toFunctor.obj a0.x).obj⟩
        hpt_eq ((r.left.app ⟨Opposite.op b.S⟩).toFunctor.obj a0.x).property
    · simp
  · rw [hpush_zero hVdim]
    simp

end HodgeAtoms.Stack
