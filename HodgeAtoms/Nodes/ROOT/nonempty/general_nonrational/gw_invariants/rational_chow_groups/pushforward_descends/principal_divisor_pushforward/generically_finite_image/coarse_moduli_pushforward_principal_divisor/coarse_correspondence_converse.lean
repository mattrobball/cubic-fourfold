module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_generic_coarse_degree_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Converse correspondence: every `k`-dimensional integral closed substack `V` of the
coarse space `M` of `W~` is the reduced image of a `k`-dimensional integral closed
substack of `W~` under `π`, in the sense of the proper pushforward of a generator.
Step of
`generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_correspondence`. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_correspondence.converse"]
theorem coarseDivisor_correspondence_converse {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (hπ : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ hM π) :
    ∀ (V : IntegralClosedSubstack (StackOver.ofAlgSpace M)),
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k →
      ∃ (i : {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (V' : IntegralClosedSubstack (StackOver.ofAlgSpace M))
        (r' : StackOver.Hom (i.1.W.toStackOver ν.source)
          (V'.W.toStackOver (StackOver.ofAlgSpace M))) (d' : ℕ),
        (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i.1)
            (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V') r' ∧
          Nonempty (((show i.1.W.toStack.toSchPseudofunctor ⟶
              V'.W.toStack.toSchPseudofunctor from r'.left) ≫
              (show V'.W.toStack.toSchPseudofunctor ⟶
                (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
                (V'.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
            (show i.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
              (i.1.W.inclusionOver ν.source).left) ≫
              (show ν.source.X.toSchPseudofunctor ⟶
                (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
          @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
            {y | ∃ a : StackFieldPoint i.1.W.toStack.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
          HasCoarseDegree i.1 V' r' d') ∧
        V' = V := by
  intro V hVdim
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hsource : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  obtain ⟨ηV, hηV⟩ := integral_points_generic V
  obtain ⟨e, he⟩ := coarseMap_pointsHomeomorph hsource M π hCoarse
  obtain ⟨g, hg⟩ := points_space_agreement_homeomorph M.left
  obtain ⟨a, hmem, hgen⟩ :
      ∃ a : StackFieldPoint ν.source.X.toSchPseudofunctor,
        V.W.objects.prop ⟨op a.S⟩ ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x) ∧
        (show dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (π.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) =
        V.W.pointsMap ηV := by
    obtain ⟨b, hb⟩ := Quot.exists_rep ηV
    set ξ : dmFiniteTypeProperStacks.points ν.source.X :=
      e.symm (g.symm (V.W.pointsMap ηV)) with hξdef
    obtain ⟨a, ha⟩ := Quot.exists_rep ξ
    have h2 : g.symm (V.W.pointsMap ηV) =
        Points.mk ⟨a.S, a.isSpecOfField,
          pt M.left.obj ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩ := by
      have h3 : e (Quot.mk _ a) = g.symm (V.W.pointsMap ηV) := by
        rw [ha, hξdef]
        exact Homeomorph.apply_symm_apply _ _
      rw [he a] at h3
      exact h3.symm
    have h3 : g.symm (show dmFiniteTypeProperStacks.points
        (StackOver.ofAlgSpace M).X from
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          (π.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) =
        Points.mk ⟨a.S, a.isSpecOfField,
          pt M.left.obj ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩ := by
      have hg1 : g (Points.mk ⟨a.S, a.isSpecOfField,
          pt M.left.obj ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩) =
          (show dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (π.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) :=
        hg ⟨a.S, a.isSpecOfField,
          pt M.left.obj ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩
      rw [← hg1]
      exact Homeomorph.symm_apply_apply _ _
    have hkey : (show dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X from
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          (π.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) = V.W.pointsMap ηV :=
      (EquivLike.apply_eq_iff_eq g.symm).mp (h3.trans h2.symm)
    have hbM : (show dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X from
        Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) = V.W.pointsMap ηV := by
      rw [← hb]
      rfl
    have hmem : V.W.objects.prop ⟨op a.S⟩
        ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x) :=
      V.W.mem_of_points_eq
        ⟨a.S, a.isSpecOfField, (π.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
        ⟨b.S, b.isSpecOfField, b.x.obj⟩ (hkey.trans hbM.symm) b.x.property
    exact ⟨a, hmem, hkey⟩
  obtain ⟨Z, hZcomp, haZ⟩ :=
    exists_inverseImageComponent_of_fieldPoint hsource π V a hmem
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hcontained : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : Z.W.toStack.toSchPseudofunctor.obj T),
      V.W.objects.prop T
        (((Pseudofunctor.StrongTrans.vcomp (Z.W.inclusionOver ν.source).left
          π.left).app T).toFunctor.obj w) := by
    intro T w
    exact isContainedInInverseImage_apply hZcomp.1 T w.1 w.2
  set r' := Z.W.liftOver V.W π hcontained with hr'def
  have hr'compat : Nonempty (((show Z.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from r'.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (V.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
      (show Z.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
        (Z.W.inclusionOver ν.source).left) ≫
        (show ν.source.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) := by
    have key := ClosedSubstack.lift_comp_inclusion V.W
      (Pseudofunctor.StrongTrans.vcomp (Z.W.inclusionOver ν.source).left
        π.left) hcontained
    exact ⟨eqToIso key⟩
  have hr'proper : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties ν.source Z)
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V) r' :=
    isProperMorphismDMStacks_of_closedSubstacks hsource hM π hπ
      Z.W V.W (closedSubstack_inherits_stack_properties ν.source Z)
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V) r' hr'compat
  have hZdim : Z.dimension = WithBot.some (Int.toNat k : ℕ∞) := by
    have hdimZ : topologicalKrullDim (dmFiniteTypeProperStacks.points Z.W.toStack) =
        Z.dimension :=
      integralClosedSubstack_points_dimension ν.source Z
    have hdimV : topologicalKrullDim (dmFiniteTypeProperStacks.points V.W.toStack) =
        V.dimension :=
      integralClosedSubstack_points_dimension (StackOver.ofAlgSpace M) V
    set Φ : dmFiniteTypeProperStacks.points Z.W.toStack → Points M.left.obj :=
      e ∘ Z.W.pointsMap with hΦdef
    set Ψ : dmFiniteTypeProperStacks.points V.W.toStack → Points M.left.obj :=
      g.symm ∘ V.W.pointsMap with hΨdef
    have hΦemb : Topology.IsEmbedding Φ :=
      e.isEmbedding.comp Z.W.pointsMap_embedding
    have hΨemb : Topology.IsEmbedding Ψ :=
      g.symm.isEmbedding.comp V.W.pointsMap_embedding
    have hkr : ∀ {α β : Type (u + 1)} [TopologicalSpace α] [TopologicalSpace β] {f : α → β}
        (hf : Topology.IsEmbedding f),
        topologicalKrullDim α = topologicalKrullDim (Set.range f) := by
      intro α β _ _ f hf
      have h1 := Topology.IsEmbedding.topologicalKrullDim_preimage hf Set.univ
      simp only [Set.preimage_univ] at h1
      rw [Set.univ_inter] at h1
      have huniv : topologicalKrullDim (Set.univ : Set α) = topologicalKrullDim α :=
        (Homeomorph.Set.univ α).isHomeomorph.topologicalKrullDim_eq _
      rw [← huniv]
      exact h1
    have hranges : Set.range Φ = Set.range Ψ := by
      apply Set.Subset.antisymm
      · rintro y ⟨t, rfl⟩
        induction t using Quot.ind with
        | _ z =>
          have hmemz : V.W.objects.prop ⟨op z.S⟩
              ((π.left.app ⟨op z.S⟩).toFunctor.obj z.x.obj) :=
            isContainedInInverseImage_apply hZcomp.1 _ z.x.obj z.x.property
          refine ⟨(show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨z.S, z.isSpecOfField,
              ⟨(π.left.app ⟨op z.S⟩).toFunctor.obj z.x.obj, hmemz⟩⟩), ?_⟩
          show g.symm (Quot.mk _ ⟨z.S, z.isSpecOfField,
              (π.left.app ⟨op z.S⟩).toFunctor.obj z.x.obj⟩) =
            e (Quot.mk _ ⟨z.S, z.isSpecOfField, z.x.obj⟩)
          have hg1 : g (Points.mk ⟨z.S, z.isSpecOfField,
              pt M.left.obj ((π.left.app ⟨op z.S⟩).toFunctor.obj z.x.obj)⟩) =
              (show dmFiniteTypeProperStacks.points (ofAlgSpace M.left) from
                Quot.mk _ ⟨z.S, z.isSpecOfField,
                  (π.left.app ⟨op z.S⟩).toFunctor.obj z.x.obj⟩) :=
            hg ⟨z.S, z.isSpecOfField,
              pt M.left.obj ((π.left.app ⟨op z.S⟩).toFunctor.obj z.x.obj)⟩
          apply_fun g using EquivLike.injective g
          exact (Homeomorph.apply_symm_apply g _).trans
            (hg1.symm.trans (congrArg g
              (he ⟨z.S, z.isSpecOfField, z.x.obj⟩).symm))
      · have hclosed : IsClosed (Set.range Φ) := by
          have h1 : IsClosed (Set.range Z.W.pointsMap) :=
            Z.W.pointsMap_isClosed_range
          have h2 : Set.range Φ = e '' Set.range Z.W.pointsMap := by
            rw [hΦdef, Set.range_comp]
          rw [h2]
          exact e.isClosedMap _ h1
        have hpt : Φ (Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, haZ⟩⟩) =
            g.symm (V.W.pointsMap ηV) := by
          show e (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
            g.symm (V.W.pointsMap ηV)
          have hg1 : g (Points.mk ⟨a.S, a.isSpecOfField,
              pt M.left.obj ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩) =
              (show dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X from
                Quot.mk _ ⟨a.S, a.isSpecOfField,
                  (π.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) :=
            hg ⟨a.S, a.isSpecOfField,
              pt M.left.obj ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩
          rw [he a, ← hgen, ← hg1, Homeomorph.symm_apply_apply]
        have hclosure : closure {Φ (Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, haZ⟩⟩)} =
            Set.range Ψ := by
          have h2 : closure {V.W.pointsMap ηV} = Set.range V.W.pointsMap := by
            apply Set.Subset.antisymm
            · apply closure_minimal _ V.W.pointsMap_isClosed_range
              exact Set.singleton_subset_iff.mpr ⟨ηV, rfl⟩
            · have hcont : Continuous V.W.pointsMap :=
                V.W.pointsMap_embedding.continuous
              have h3 : V.W.pointsMap '' closure {ηV} ⊆
                  closure (V.W.pointsMap '' {ηV}) :=
                image_closure_subset_closure_image hcont
              rw [Set.image_singleton] at h3
              have h4 : closure {ηV} = Set.univ := isGenericPoint_def.mp hηV
              rw [h4, Set.image_univ] at h3
              exact h3
          have h5 : closure {g.symm (V.W.pointsMap ηV)} =
              g.symm '' closure {V.W.pointsMap ηV} := by
            have h6 : ({g.symm (V.W.pointsMap ηV)} : Set (Points M.left.obj)) =
                g.symm '' {V.W.pointsMap ηV} :=
              (Set.image_singleton).symm
            rw [h6, ← Homeomorph.image_closure]
          calc closure {Φ (Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, haZ⟩⟩)} =
                g.symm '' closure {V.W.pointsMap ηV} := by rw [hpt, h5]
            _ = g.symm '' Set.range V.W.pointsMap := congrArg _ h2
            _ = Set.range Ψ := by
                  rw [hΨdef]
                  exact (Set.range_comp _ _).symm
        intro y hy
        rw [← hclosure] at hy
        have hptmem : Φ (Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, haZ⟩⟩) ∈
            Set.range Φ := ⟨_, rfl⟩
        exact closure_minimal (Set.singleton_subset_iff.mpr hptmem) hclosed hy
    rw [← hdimZ, hkr hΦemb, hranges, ← hkr hΨemb, hdimV, hVdim.1]
  have hr'dense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    have hηmem : ηV ∈ {y | ∃ aZ : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨aZ.S, aZ.isSpecOfField,
            (r'.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x⟩)} := by
      refine ⟨⟨a.S, a.isSpecOfField, ⟨a.x, haZ⟩⟩, ?_⟩
      have hobj : (r'.left.app ⟨op a.S⟩).toFunctor.obj ⟨a.x, haZ⟩ =
          ⟨(π.left.app ⟨op a.S⟩).toFunctor.obj a.x, hmem⟩ := rfl
      rw [hobj]
      symm
      apply ClosedSubstack.pointsMap_injective V.W
      exact hgen
    have hηdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) {ηV} := by
      rw [dense_iff_closure_eq]
      exact isGenericPoint_def.mp hηV
    exact @Dense.mono _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) _
      _ (fun y hy => by rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hηmem) hηdense
  obtain ⟨d', hd'⟩ := flatProperGenericCoarseDegreeExists Z V r' hr'proper hr'dense
  exact ⟨⟨Z, hZdim, hk⟩, V, r', d', ⟨hr'proper, hr'compat, hr'dense, hd'⟩, rfl⟩

end HodgeAtoms.Stack
