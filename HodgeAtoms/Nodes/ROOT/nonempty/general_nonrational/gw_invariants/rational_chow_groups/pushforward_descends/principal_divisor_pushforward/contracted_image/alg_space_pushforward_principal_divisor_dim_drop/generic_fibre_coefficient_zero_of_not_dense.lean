module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.dense_open_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.support_in_image
import TauCeti.Topology.KrullDimension.Irreducible

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In the non-dominant case, the coefficient at `V` of the pushforward of the principal
divisor is zero: the reduced image of `MW₁` in `M₂` is a proper closed substack of the
integral space `M₂` of dimension `k`, hence of dimension less than `k`, so no divisor on
the normalization pushes forward to the `k`-dimensional `V`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_zero_of_not_dense"]
theorem genericFibre_coefficient_eq_zero_of_not_dense {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_not_dense : ¬ DenseRange (Points.map g.left.hom)) :
    ∀ (r : (substackFunctionField (StackOver.ofAlgSpace M₁) MW₁)ˣ)
      (V : {V : IntegralClosedSubstack (StackOver.ofAlgSpace M₂) //
        V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      cyclePushforward hM₁ hM₂ gStack hg_proper k
        (cyclePushforward
          ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
            νM₁.sourceWhole.isFiniteType⟩
          hM₁
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W)
          (normalization_pushforward_proper (StackOver.ofAlgSpace M₁) MW₁ νM₁) k
          (principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r)) V = 0 := by
  classical
  intro r V
  have hWtilde : IsDeligneMumford νM₁.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νM₁.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νM₁.source :=
    ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
      νM₁.sourceWhole.isFiniteType⟩
  have hνincl : IsProperMorphismDMStacks hWtilde hM₁
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
        νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) :=
    normalization_pushforward_proper (StackOver.ofAlgSpace M₁) MW₁ νM₁
  have hq : IsProperMorphismDMStacks hWtilde hM₂
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
        gStack) :=
    dmStackProperComposition hWtilde hM₁ hM₂ _ gStack hνincl hg_proper
  obtain ⟨V₀, hWs, hVs, factor, hfactor, hcomm, hdense0⟩ :=
    reducedImageFactorization hM₁ hM₂ gStack hg_proper MW₁
  have hdimY : @topologicalKrullDim
        (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X)
        (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X) =
      WithBot.some (Int.toNat k : ℕ∞) := by
    obtain ⟨e, -⟩ := points_space_agreement_homeomorph M₂.left
    have hFT : HoldsViaSome @LocallyOfFiniteType M₂.hom.hom :=
      ((algebraic_space_agreement_finite_type M₂ inferInstance
        inferInstance).mp hM₂.2.2).2
    have hdimPts : topologicalKrullDim (Points M₂.left.obj) =
        WithBot.some (Int.toNat k : ℕ∞) := by
      rw [← hB_dim]
      exact (denseOpen_dimension_eq M₂.hom.hom hFT hM₂_int.1 jB hjB_open
        hjB_dense).symm
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (ofAlgSpace M₂.left)) :=
      dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M₂.left)
    exact (@IsHomeomorph.topologicalKrullDim_eq _ _
      inferInstance (dmFiniteTypeProperStacks.pointsTopology _) (⇑e)
      e.isHomeomorph).symm.trans hdimPts
  have hdimV0le : V₀.dimension ≤ WithBot.some (Int.toNat k : ℕ∞) := by
    have hdimA : @topologicalKrullDim
          (dmFiniteTypeProperStacks.points V₀.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack) =
        V₀.dimension :=
      integralClosedSubstack_points_dimension (StackOver.ofAlgSpace M₂) V₀
    obtain ⟨ι, hι, -⟩ := ClosedSubstack.exists_isClosedEmbedding_points V₀.W
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) :=
      dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X
    have hle : @topologicalKrullDim
          (dmFiniteTypeProperStacks.points V₀.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack) ≤
        @topologicalKrullDim
          (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X)
          (dmFiniteTypeProperStacks.pointsTopology
            (StackOver.ofAlgSpace M₂).X) :=
      hι.isInducing.topologicalKrullDim_le
    rw [hdimA, hdimY] at hle
    exact hle
  have hV0dim_ne : V₀.dimension ≠
      if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥ := by
    rw [if_pos (by omega : 0 ≤ k + 1)]
    intro hEq
    rw [hEq] at hdimV0le
    have h1 : (k + 1).toNat = k.toNat + 1 := by omega
    rw [h1] at hdimV0le
    have h2 : ((k.toNat + 1 : ℕ) : ℕ∞) ≤ (Int.toNat k : ℕ∞) :=
      by exact_mod_cast WithBot.coe_le_coe.mp hdimV0le
    have h3 : (k.toNat + 1 : ℕ∞) ≤ (k.toNat : ℕ∞) := by exact_mod_cast h2
    have h4 : k.toNat + 1 ≤ k.toNat := by exact_mod_cast h3
    omega
  have ht_ne : V.1 ≠ V₀ := by
    intro hEq
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points MW₁.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology MW₁.W.toStack
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) :=
      dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology
        (StackOver.ofAlgSpace M₂).toOver.left
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₁).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology
        (StackOver.ofAlgSpace M₁).toOver.left
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points
          (ClosedSubstack.toStackOver (StackOver.ofAlgSpace M₂) V₀.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points
          (ClosedSubstack.toStackOver (StackOver.ofAlgSpace M₁) MW₁.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points
          (ClosedSubstack.toStackOver (StackOver.ofAlgSpace M₂) V₀.W).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points
          (ClosedSubstack.toStackOver (StackOver.ofAlgSpace M₁) MW₁.W).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hdimA : @topologicalKrullDim
          (dmFiniteTypeProperStacks.points V₀.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack) =
        WithBot.some (Int.toNat k : ℕ∞) := by
      have h : @topologicalKrullDim
            (dmFiniteTypeProperStacks.points V₀.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack) =
          V₀.dimension :=
        integralClosedSubstack_points_dimension (StackOver.ofAlgSpace M₂) V₀
      rw [h, ← hEq]
      exact V.2.1
    obtain ⟨ι, hι, hι_apply⟩ := ClosedSubstack.exists_isClosedEmbedding_points V₀.W
    have hirrY : IrreducibleSpace
        (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) := by
      obtain ⟨e, -⟩ := points_space_agreement_homeomorph M₂.left
      haveI : IrreducibleSpace (Points M₂.left.obj) := hM₂_int.2.2
      letI : TopologicalSpace
          (dmFiniteTypeProperStacks.points (ofAlgSpace M₂.left)) :=
        dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M₂.left)
      have h2 := (IrreducibleSpace.isIrreducible_univ
        (Points M₂.left.obj)).image (⇑e) e.continuous.continuousOn
      have himg : (⇑e '' Set.univ) = Set.univ := by
        rw [Set.image_univ, Set.range_eq_univ.2 e.surjective]
      rw [himg] at h2
      exact (irreducibleSpace_def _).2 h2
    haveI := hirrY
    have hdenseι : DenseRange ι := by
      by_contra hnd
      have hlt : topologicalKrullDim
            (dmFiniteTypeProperStacks.points V₀.W.toStack) <
          topologicalKrullDim
            (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) :=
        hι.isInducing.topologicalKrullDim_lt hnd (by
          rw [hdimA]
          exact fun h => ENat.natCast_ne_top _ (WithBot.coe_eq_top.mp h))
      have heq : topologicalKrullDim
            (dmFiniteTypeProperStacks.points V₀.W.toStack) =
          topologicalKrullDim
            (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) :=
        hdimA.trans hdimY.symm
      exact lt_irrefl _ (heq ▸ hlt)
    have hsurjι : Function.Surjective ι := by
      have hr : Set.range ι = Set.univ := by
        have hcl : IsClosed (Set.range ι) := hι.isClosed_range
        have hdense : closure (Set.range ι) = Set.univ :=
          hdenseι.closure_range
        rwa [hcl.closure_eq] at hdense
      exact Set.range_eq_univ.mp hr
    obtain ⟨e⟩ := hcomm
    obtain ⟨fV, hfVcont, hfV⟩ := stackPoints_map_continuous
      (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₂) V₀.W).left
    obtain ⟨fg, hfgcont, hfg⟩ := stackPoints_map_continuous gStack.left
    have hfVeq : fV = ι := by
      funext y
      induction y using Quot.ind with
      | mk a =>
        exact (hfV a).trans (hι_apply a).symm
    have hsurjfV : Function.Surjective fV := hfVeq.symm ▸ hsurjι
    set Sg : Set (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) :=
      {y | ∃ b : StackFieldPoint (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X from
          Quot.mk _ ⟨b.S, b.isSpecOfField,
            (gStack.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} with hSgdef
    have hSgdense : Dense Sg := by
      have himg : Dense (fV ''
          {y | ∃ a : StackFieldPoint MW₁.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₀.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField,
                (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :=
        hsurjfV.denseRange.dense_image hfVcont hdense0
      refine himg.mono ?_
      rintro y ⟨z, ⟨a, rfl⟩, rfl⟩
      refine ⟨⟨a.S, a.isSpecOfField, a.x.obj⟩, ?_⟩
      refine (hfV ⟨a.S, a.isSpecOfField,
        (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩).trans ?_
      let m := (e.hom.as.app ⟨op a.S⟩).toNatTrans.app a.x
      have hm := ((StackOver.ofAlgSpace M₂).X.isGroupoid a.S).all_isIso m
      exact Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _,
        ⟨((StackOver.ofAlgSpace M₂).X.toSchPseudofunctor.map
          (𝟙 a.S).op.toLoc).toFunctor.mapIso (@asIso _ _ _ _ m hm)⟩⟩
    have hrangefg : Set.range fg = Sg := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        induction z using Quot.ind with
        | mk b =>
          exact ⟨b, hfg b⟩
      · rintro ⟨b, rfl⟩
        exact ⟨(show dmFiniteTypeProperStacks.points
            (StackOver.ofAlgSpace M₁).X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩), hfg b⟩
    have hfgdense : DenseRange fg := by
      show Dense (Set.range fg)
      rw [hrangefg]
      exact hSgdense
    obtain ⟨e1, he1⟩ := points_space_agreement_homeomorph M₁.left
    obtain ⟨e2, he2⟩ := points_space_agreement_homeomorph M₂.left
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (ofAlgSpace M₁.left)) :=
      dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M₁.left)
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (ofAlgSpace M₂.left)) :=
      dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M₂.left)
    have hcomp : (⇑e2) ∘ (Points.map g.left.hom) = fg ∘ (⇑e1) := by
      funext y
      induction y using Points.ind with
      | mk a =>
        have step1 : e2 (Points.map g.left.hom (Points.mk a)) =
            (show dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X from
              Quot.mk _ ⟨a.S, a.isSpecOfField,
                (show ULift.{u + 1} (Discrete (M₂.left.obj.obj (op a.S)))
                  from ⟨⟨g.left.hom.app _ a.x⟩⟩)⟩) := by
          rw [Points.map_mk, he2]
          rfl
        have step2 : (show dmFiniteTypeProperStacks.points
              (StackOver.ofAlgSpace M₂).X from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (show ULift.{u + 1} (Discrete (M₂.left.obj.obj (op a.S)))
                from ⟨⟨g.left.hom.app _ a.x⟩⟩)⟩) =
            fg (show dmFiniteTypeProperStacks.points
              (StackOver.ofAlgSpace M₁).X from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (show ULift.{u + 1} (Discrete (M₁.left.obj.obj (op a.S)))
                from ⟨⟨a.x⟩⟩)⟩) := by
          have h := (hfg ⟨a.S, a.isSpecOfField,
            (show ULift.{u + 1} (Discrete (M₁.left.obj.obj (op a.S)))
              from ⟨⟨a.x⟩⟩)⟩).symm
          rwa [hg_eq] at h
        have step3 : fg (show dmFiniteTypeProperStacks.points
              (StackOver.ofAlgSpace M₁).X from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (show ULift.{u + 1} (Discrete (M₁.left.obj.obj (op a.S)))
                from ⟨⟨a.x⟩⟩)⟩) =
            fg (e1 (Points.mk a)) := by
          rw [he1]
          rfl
        show e2 (Points.map g.left.hom (Points.mk a)) = fg (e1 (Points.mk a))
        exact step1.trans (step2.trans step3)
    have hdense2 : DenseRange (Points.map g.left.hom) := by
      have hdensecomp : DenseRange ((⇑e2) ∘ (Points.map g.left.hom)) := by
        rw [hcomp]
        exact denseRange_iff_closure_range.2 (by
          have hr : Set.range (fg ∘ (⇑e1)) = Set.range fg := by
            ext y
            constructor
            · rintro ⟨x, rfl⟩
              exact ⟨e1 x, rfl⟩
            · rintro ⟨x, rfl⟩
              obtain ⟨w, hw⟩ := e1.surjective x
              exact ⟨w, congrArg fg hw⟩
          exact hr.symm ▸ hfgdense.closure_range)
      apply denseRange_iff_closure_range.2
      apply Set.eq_univ_of_forall
      intro y
      have hmem : e2 y ∈ closure (Set.range ((⇑e2) ∘ Points.map g.left.hom)) := by
        rw [denseRange_iff_closure_range.mp hdensecomp]
        exact Set.mem_univ _
      have hsub : e2.symm (e2 y) ∈
          closure ((⇑e2.symm) '' Set.range ((⇑e2) ∘ Points.map g.left.hom)) :=
        image_closure_subset_closure_image e2.symm.continuous
          ⟨e2 y, hmem, rfl⟩
      have hrng : (⇑e2.symm) ''
          Set.range ((⇑e2) ∘ Points.map g.left.hom) =
          Set.range (Points.map g.left.hom) := by
        ext z
        constructor
        · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, by simp⟩
        · rintro ⟨x, rfl⟩
          exact ⟨e2 (Points.map g.left.hom x), ⟨x, rfl⟩, by simp⟩
      rw [hrng, e2.symm_apply_apply] at hsub
      exact hsub
    exact hg_not_dense hdense2
  have hcoeff : cyclePushforward hM₁ hM₂ gStack hg_proper k
        (cyclePushforward
          ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
            νM₁.sourceWhole.isFiniteType⟩
          hM₁
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W)
          (normalization_pushforward_proper (StackOver.ofAlgSpace M₁) MW₁ νM₁) k
          (principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r)) V =
      cyclePushforward hWtilde hM₂
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack) hq k
        (principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r) V := by
    have h := LinearMap.congr_fun
      ((properCyclePushforwardFunctoriality νM₁.source hWtilde k).2
        (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂) hM₁ hM₂
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W)
        gStack hνincl hg_proper hq)
      (principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r)
    dsimp only [LinearMap.comp_apply] at h
    have hV := congrArg
      (fun z : rationalCycleGroupDMStack (StackOver.ofAlgSpace M₂)
        hM₂.1 hM₂.2.1 hM₂.2.2 k => z V) h
    exact hV.symm
  rw [hcoeff]
  exact pushforward_normalization_coeff_eq_zero_of_ne_image hM₁ hM₂ gStack hg_proper
    k MW₁ hMW₁_dim νM₁ V₀ hWs hVs factor hfactor hcomm hdense0 hq hV0dim_ne
    (principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r) V ht_ne

end HodgeAtoms.Stack
