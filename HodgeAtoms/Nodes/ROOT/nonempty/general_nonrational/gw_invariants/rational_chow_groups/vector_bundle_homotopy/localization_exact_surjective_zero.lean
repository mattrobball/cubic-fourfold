module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.pushforward_descends
import Mathlib.RingTheory.RegularLocalRing.Defs

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Restricting a proper pushforward from a closed substack to its open complement gives zero. -/
@[blueprint "localization_exact_surjective_zero"]
theorem chowLocalizationPushRestrictZero
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hi : IsProperMorphismDMStacks hZ hX (Z₀.inclusionOver X))
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) :
    let hdesc : Submodule.map (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
        (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k) ≤
          rationalEquivalenceSubspace K X hX k := by
      obtain ⟨hdesc, _⟩ := pushforward_descends K k
      exact hdesc hZ hX (Z₀.inclusionOver X) hi
    let push : (rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 k ⧸
        rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k) →ₗ[ℚ]
      (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) :=
      (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k).mapQ
        (rationalEquivalenceSubspace K X hX k)
        (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
        (Submodule.map_le_iff_le_comap.mp hdesc)
    let restrict : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
      (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 k ⧸
        rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU k) :=
      cast (congrArg (fun d => (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) (Int.add_zero k))
        (FlatPullback K hU hX (Z₀.openComplement X).2 hj 0 hjdim k)
    ∀ y, restrict (push y) = 0 := by
  intro hdesc push restrict y
  have hpush : push = (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k).mapQ
      (rationalEquivalenceSubspace K X hX k)
      (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
      (Submodule.map_le_iff_le_comap.mp hdesc) := rfl
  have hrestrict : restrict =
      cast (congrArg (fun d => (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) (Int.add_zero k))
        (FlatPullback K hU hX (Z₀.openComplement X).2 hj 0 hjdim k) := rfl
  have cast_map_apply (m n : ℤ) (h : m = n)
      (f : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 m ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU m))
      (x : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) :
      cast (congrArg (fun d => (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) h) f x =
        cast (congrArg (fun d => (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1
            hU.2.2 d ⧸ rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) h) (f x) := by
    cases h
    rfl
  have cast_zero (m n : ℤ) (h : m = n) :
      cast (congrArg (fun d => (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1
          hU.2.2 d ⧸ rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) h)
        (0 : rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 m ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU m) = 0 := by
    cases h
    rfl
  have key : ∀ z : rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 k,
      flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k
        (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k z) = 0 := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | single w b =>
      rcases w with ⟨W, hw⟩
      have hw1 : Finsupp.single (⟨W, hw⟩ : {W' : IntegralClosedSubstack (Z₀.toStackOver X) //
          W'.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) b =
          b • Finsupp.single (⟨W, hw⟩ : {W' : IntegralClosedSubstack (Z₀.toStackOver X) //
            W'.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) 1 :=
        (Finsupp.smul_single_one _ b).symm
      rw [hw1, map_smul, map_smul]
      obtain ⟨V, r, _d, _hproper, hcomm', hdense', _hcoarse, h1, h2n⟩ :=
        cyclePushforward_single_spec hZ hX (Z₀.inclusionOver X) hi k ⟨W, hw⟩
      by_cases hVdim : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
      · rw [h1 hVdim, flatPullbackCycleMap_apply, Finsupp.linearCombination_single]
        have hVW : V.W ≤ Z₀ := by
          letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
            dmFiniteTypeProperStacks.pointsTopology X.X
          letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
            dmFiniteTypeProperStacks.pointsTopology V.W.toStack
          letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z₀.toStack) :=
            dmFiniteTypeProperStacks.pointsTopology Z₀.toStack
          obtain ⟨i, hiEmb, hmap⟩ := Z₀.exists_isClosedEmbedding_points
          obtain ⟨i', hi'Emb, hmap'⟩ := V.W.exists_isClosedEmbedding_points
          let D : Set (dmFiniteTypeProperStacks.points X.X) :=
            {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points X.X from
                Quot.mk _ ⟨a.S, a.isSpecOfField,
                  ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩)}
          have hD' : i' '' {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points V.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}
              = D := by
            ext y
            constructor
            · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
              exact ⟨a, hmap' ⟨a.S, a.isSpecOfField,
                (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩⟩
            · rintro ⟨a, rfl⟩
              exact ⟨_, ⟨a, rfl⟩, hmap' ⟨a.S, a.isSpecOfField,
                (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩⟩
          have hDsub : D ⊆ Set.range i := by
            rintro y ⟨a, rfl⟩
            let e := Classical.choice hcomm'
            have hpt : (show dmFiniteTypeProperStacks.points X.X from
                Quot.mk _ ⟨a.S, a.isSpecOfField,
                  ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩) =
                (show dmFiniteTypeProperStacks.points X.X from
                  Quot.mk _ ⟨a.S, a.isSpecOfField,
                    (((W.W.inclusionOver (Z₀.toStackOver X)).left ≫
                      (Z₀.inclusionOver X).left).app ⟨op a.S⟩).toFunctor.obj a.x⟩) := by
              refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
              let m : ((V.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj
                    ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x) ⟶
                  (((W.W.inclusionOver (Z₀.toStackOver X)).left ≫
                    (Z₀.inclusionOver X).left).app ⟨op a.S⟩).toFunctor.obj a.x :=
                (e.hom.as.app ⟨op a.S⟩).toNatTrans.app a.x
              have hm := (X.X.isGroupoid a.S).all_isIso m
              exact (X.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso
                (@asIso _ _ _ _ m hm)
            exact ⟨_, (hmap ⟨a.S, a.isSpecOfField,
              ((W.W.inclusionOver (Z₀.toStackOver X)).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩).trans
                hpt.symm⟩
          have hrange' : Set.range i' ⊆ Set.range i := by
            have hclosure : Set.range i' = closure D := by
              apply le_antisymm
              · rw [← hD', ← Set.image_univ, ← hdense'.closure_eq]
                exact image_closure_subset_closure_image hi'Emb.continuous
              · exact closure_minimal (hD' ▸ Set.image_subset_range _ _) hi'Emb.isClosed_range
            rw [hclosure]
            exact closure_minimal hDsub hiEmb.isClosed_range
          apply ClosedSubstack.le_iff.mpr
          intro T z₀' hz₀'
          refine IntegralClosedSubstack.map_mem_of_fieldPoints V (V.W.inclusionOver X).left Z₀
            (fun a => ?_) T ⟨z₀', hz₀'⟩
          obtain ⟨q, hq⟩ : i' (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range i :=
            hrange' ⟨_, rfl⟩
          induction q using Quot.ind with
          | mk b =>
            exact ClosedSubstack.mem_of_points_eq Z₀ ⟨a.S, a.isSpecOfField, a.x.obj⟩
              ⟨b.S, b.isSpecOfField, b.x.obj⟩
              (by rw [← hmap' a, ← hq]; exact hmap ⟨b.S, b.isSpecOfField, b.x⟩) b.x.property
        have hempty : ∀ Z : IntegralClosedSubstack (Z₀.openComplement X).1,
            ¬ IsInverseImageComponent (Z₀.openComplement X).2 V Z := by
          intro Z hZ
          obtain ⟨hcont, _⟩ := hZ
          obtain ⟨w₀⟩ := Z.irreducible.toNonempty
          induction w₀ using Quot.ind with
          | mk a =>
            obtain ⟨⟨xhat, hhxhat⟩, hzz⟩ := a.x
            let z' : ↥((Z₀.openComplement X).fst.X.toSchPseudofunctor.obj ⟨op a.S⟩) :=
              ⟨xhat, hhxhat⟩
            have hVmem : V.W.objects.prop ⟨op a.S⟩
                (((Z₀.openComplement X).2.left.app ⟨op a.S⟩).toFunctor.obj z') :=
              isContainedInInverseImage_apply hcont ⟨op a.S⟩ z' hzz
            have hZ₀mem : Z₀.objects.prop ⟨op a.S⟩
                (((Z₀.openComplement X).2.left.app ⟨op a.S⟩).toFunctor.obj z') :=
              hVW ⟨op a.S⟩ _ hVmem
            obtain ⟨K₀, hK₀, he⟩ := a.isSpecOfField
            obtain ⟨e⟩ := he
            letI : Field ↥K₀ := hK₀.toField
            exact hhxhat ↥K₀ e.inv (Z₀.isClosedUnderMapObj.map_obj hZ₀mem e.inv.op.toLoc)
        have hzero : flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k V
            hVdim.1 hVdim.2
            (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim
              k V hVdim.1 hVdim.2) = 0 :=
          flatPullbackBasisCycle_eq_zero_of_forall_not hU hX (Z₀.openComplement X).2 hj 0 hjdim
            k V hVdim.1 hVdim.2
            (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim
              k V hVdim.1 hVdim.2)
            hempty
        dsimp only
        rw [hzero, smul_zero, smul_zero]
      · rw [h2n hVdim, map_zero, smul_zero]
  refine Submodule.Quotient.induction_on _ y fun z => ?_
  rw [hrestrict, hpush, Submodule.mapQ_apply, cast_map_apply, FlatPullback_mkQ,
    Submodule.mapQ_apply, key z, Submodule.Quotient.mk_zero, cast_zero]
  all_goals omega

end HodgeAtoms.Stack
