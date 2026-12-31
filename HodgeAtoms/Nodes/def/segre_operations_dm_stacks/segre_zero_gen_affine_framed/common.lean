module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.smooth_flat_pullback_length_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_cycle_pushforward_single_eq_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.pushforward_descends
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Top-degree rational Chow group of an affine integral scheme stack is spanned by the whole
class, which is nonzero. -/
theorem segreZero_top_span_aux
    {K : Type u} [Field K] (m : ℤ) (hm : 0 ≤ m)
    (Z : Over (Spec (CommRingCat.of K)))
    (hTZ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (WZ : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hWZtop : WZ.W.objects.prop = ⊤)
    (hWZdim : WZ.dimension = WithBot.some (Int.toNat m : ℕ∞)) :
    ((rationalChowQuotientComparison
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m).exists.choose
      (Submodule.Quotient.mk (Finsupp.single ⟨WZ, hWZdim, hm⟩ (1 : ℚ)))) ≠ 0 ∧
    ∀ γ : rationalChowGroup
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X m,
      ∃ c : ℚ, γ = c •
        ((rationalChowQuotientComparison
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WZ, hWZdim, hm⟩ (1 : ℚ)))) := by
  classical
  have hDimLe : ∀ V : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))),
      V.dimension ≤ WZ.dimension := by
    intro V
    have h1 := integralClosedSubstack_points_dimension
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) V
    have h2 := integralClosedSubstack_points_dimension
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) WZ
    have hembW : Function.Surjective (ClosedSubstack.pointsMap WZ.W) := by
      intro y
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, ?_⟩⟩, rfl⟩
      rw [hWZtop]
      trivial
    have hhomeo : @topologicalKrullDim _ (dmFiniteTypeProperStacks.pointsTopology
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X) =
        @topologicalKrullDim _ (dmFiniteTypeProperStacks.pointsTopology WZ.W.toStack) := by
      have hIso : @IsHomeomorph _ _
          (dmFiniteTypeProperStacks.pointsTopology WZ.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
          WZ.W.pointsMap :=
        (@isHomeomorph_iff_isEmbedding_surjective _ _
          (dmFiniteTypeProperStacks.pointsTopology WZ.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
          WZ.W.pointsMap).mpr ⟨ClosedSubstack.pointsMap_embedding WZ.W, hembW⟩
      exact (@IsHomeomorph.topologicalKrullDim_eq _ _
        (dmFiniteTypeProperStacks.pointsTopology WZ.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
        WZ.W.pointsMap hIso).symm
    have hle : @topologicalKrullDim _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) ≤
        @topologicalKrullDim _ (dmFiniteTypeProperStacks.pointsTopology
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X) :=
      @Topology.IsInducing.topologicalKrullDim_le _ _
        (dmFiniteTypeProperStacks.pointsTopology
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        V.W.pointsMap
        (@Topology.IsEmbedding.isInducing _ _
          V.W.pointsMap
          (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
          (ClosedSubstack.pointsMap_embedding V.W))
    calc V.dimension
        = @topologicalKrullDim _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) := h1.symm
      _ ≤ @topologicalKrullDim _ (dmFiniteTypeProperStacks.pointsTopology
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X) := hle
      _ = @topologicalKrullDim _ (dmFiniteTypeProperStacks.pointsTopology WZ.W.toStack) := hhomeo
      _ = WZ.dimension := h2
  have hUniq : ∀ V : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))),
      V.dimension = WithBot.some (Int.toNat m : ℕ∞) → V = WZ := by
    intro V hVdim
    refine closedSubstack_eq_of_le_of_dimension_le V WZ ?_ ?_ ?_
    · rw [ClosedSubstack.le_iff]
      intro T w _
      rw [hWZtop]
      trivial
    · rw [hWZdim]
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
    · rw [hWZdim, hVdim]
  have hSub : rationalEquivalenceSubspace K
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m = ⊥ := by
    rw [rationalEquivalenceSubspace_eq]
    refine le_antisymm ?_ bot_le
    rw [Submodule.span_le]
    intro z hz
    obtain ⟨W, hW, ν, f, rfl⟩ := hz
    exfalso
    have hle := hDimLe W
    rw [hWZdim, hW] at hle
    have hm1 : (0 : ℤ) ≤ m + 1 := by omega
    rw [ite_eq_left hm1] at hle
    have hnat : (m + 1).toNat = m.toNat + 1 := by omega
    rw [hnat] at hle
    have hle' : ((m.toNat + 1 : ℕ) : ℕ∞) ≤ (m.toNat : ℕ∞) := WithBot.coe_le_coe.mp hle
    exact Nat.not_succ_le_self m.toNat (Nat.cast_le.mp hle')
  have hCyc : ∀ α : rationalCycleGroupDMStack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ.1 hTZ.2.1 hTZ.2.2 m,
      α = (α ⟨WZ, hWZdim, hm⟩) • Finsupp.single ⟨WZ, hWZdim, hm⟩ (1 : ℚ) := by
    intro α
    ext V
    obtain rfl : V = ⟨WZ, hWZdim, hm⟩ := Subtype.ext (hUniq V.1 V.2.1)
    simp
  refine ⟨?_, ?_⟩
  · intro h0
    have hmk0 : (Submodule.Quotient.mk
        (p := rationalEquivalenceSubspace K
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m)
        (Finsupp.single (⟨WZ, hWZdim, hm⟩ :
          {V : IntegralClosedSubstack
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) //
            V.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}) (1 : ℚ))) = 0 := by
      have h1 : (rationalChowQuotientComparison
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m).exists.choose.symm
          ((rationalChowQuotientComparison
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨WZ, hWZdim, hm⟩ (1 : ℚ)))) =
          Submodule.Quotient.mk (Finsupp.single ⟨WZ, hWZdim, hm⟩ (1 : ℚ)) :=
        LinearEquiv.apply_symm_apply _ _
      rw [h0] at h1
      simpa using h1.symm
    have hmem : Finsupp.single (⟨WZ, hWZdim, hm⟩ :
          {V : IntegralClosedSubstack
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) //
            V.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}) (1 : ℚ) ∈
        rationalEquivalenceSubspace K
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m := by
      rwa [Submodule.Quotient.mk_eq_zero] at hmk0
    rw [hSub] at hmem
    have : Finsupp.single (⟨WZ, hWZdim, hm⟩ :
          {V : IntegralClosedSubstack
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) //
            V.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}) (1 : ℚ) = 0 :=
      (Submodule.mem_bot ℚ).mp hmem
    simp at this
  · intro γ
    obtain ⟨α, hα⟩ := Submodule.mkQ_surjective
      (rationalEquivalenceSubspace K
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m)
      ((rationalChowQuotientComparison
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m).exists.choose.symm γ)
    refine ⟨α ⟨WZ, hWZdim, hm⟩, ?_⟩
    have hγ : γ = (rationalChowQuotientComparison
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m).exists.choose
        ((rationalEquivalenceSubspace K
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m).mkQ α) := by
      rw [hα]
      exact (LinearEquiv.apply_symm_apply _ _).symm
    rw [hγ]
    conv_lhs => rw [hCyc α]
    rw [map_smul, map_smul]
    rfl

/-- Flat pullback of the whole class along a representable open immersion between scheme stacks is
the whole class of the open substack, up to the degree cast `m = m + 0`. -/
theorem segreZero_open_pullback_whole_aux
    {K : Type u} [Field K] (m : ℤ) (hm : 0 ≤ m)
    {SU SV : StackOver (Spec (CommRingCat.of K))}
    (hTU : IsDeligneMumford SU.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack SU ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack SU)
    (hTV : IsDeligneMumford SV.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack SV ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack SV)
    (g : StackOver.Hom SV SU)
    (hgOpen : representableOpenImmersion SU.X.toSchPseudofunctor SV.X.toSchPseudofunctor g.left)
    (hgFlat : IsFlatMorphismDMStacks g.left)
    (hgDim : IsPureRelativeDimensionDMStacks g.left 0)
    (WU : IntegralClosedSubstack SU) (hWUtop : WU.W.objects.prop = ⊤)
    (hWUdim : WU.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (WV : IntegralClosedSubstack SV) (hWVtop : WV.W.objects.prop = ⊤)
    (hWVdim : WV.dimension = WithBot.some (Int.toNat m : ℕ∞)) :
    rationalChowFlatPullback hTV hTU g hgFlat 0 hgDim m
        ((rationalChowQuotientComparison SU hTU m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUdim, hm⟩ (1 : ℚ)))) =
      cast (congrArg (rationalChowGroup SV.X) (by simp : m = m + ((0 : ℕ) : ℤ)))
        ((rationalChowQuotientComparison SV hTV m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ)))) := by
  classical
  have hcont : ∀ Z : IntegralClosedSubstack SV,
      IsContainedInInverseImage g.left WU.W Z.W := by
    intro Z
    exact (isContainedInInverseImage_iff g.left WU.W Z.W).mpr fun T x _ => by
      show WU.W.objects.prop T _
      rw [hWUtop]
      trivial
  have hWVcomp : IsInverseImageComponent g WU WV := by
    refine ⟨hcont WV, fun Z' _ _ => ?_⟩
    rw [ClosedSubstack.le_iff]
    intro T x _
    rw [hWVtop]
    trivial
  have hcompUniq : ∀ Z : IntegralClosedSubstack SV,
      IsInverseImageComponent g WU Z → Z = WV := by
    intro Z hZ
    have hle : Z.W ≤ WV.W := by
      rw [ClosedSubstack.le_iff]
      intro T x _
      rw [hWVtop]
      trivial
    have hge : WV.W ≤ Z.W := hZ.2 WV (hcont WV) hle
    exact integralClosedSubstack_eq_of_W_eq (le_antisymm hle hge)
  have hlen1 : HasFlatPullbackLength g WU WV 1 := by
    have hgSmooth : IsRepresentableWith (HoldsViaSome @Smooth) g.left := by
      refine ⟨hgOpen.1, hgOpen.2.1, fun T t => ?_⟩
      obtain ⟨R, W, e, hjOpen⟩ := hgOpen.2.2 T t
      have hj : IsOpenImmersion (yoneda.preimage (e.inv ≫ R.toBase)) := hjOpen
      exact ⟨R, (holdsViaSome_iff_exists R.toBase).mpr
        ⟨⟨W, e.inv, EtaleAtlas.of_isIso e.inv⟩,
          (inferInstance : Smooth (yoneda.preimage (e.inv ≫ R.toBase)))⟩⟩
    exact hasFlatPullbackLength_one_of_smooth g hgSmooth WU WV hWVcomp
  have hbasis :
      flatPullbackBasisCycle hTV hTU g hgFlat 0 hgDim m WU hWUdim hm
          (flat_pullback_dimension_over_field K hTV hTU g hgFlat 0 hgDim m WU hWUdim hm) =
        Finsupp.single
          ⟨WV, flat_pullback_dimension_over_field K hTV hTU g hgFlat 0 hgDim m WU hWUdim hm
              WV hWVcomp, add_nonneg hm (Int.natCast_nonneg 0)⟩ (1 : ℚ) := by
    have := inverse_image_components_finite hTV hTU g hgFlat WU
    let : Fintype {Z : IntegralClosedSubstack SV // IsInverseImageComponent g WU Z} :=
      Fintype.ofFinite _
    rw [flatPullbackBasisCycle_apply]
    have huniv : (Finset.univ : Finset {Z : IntegralClosedSubstack SV //
        IsInverseImageComponent g WU Z}) = {⟨WV, hWVcomp⟩} := by
      ext ⟨Z, hZ⟩
      simp [hcompUniq Z hZ]
    rw [huniv, Finset.sum_singleton]
    have hchoose : Classical.choose (inverse_image_length_exists hTV hTU g WU WV hWVcomp) = 1 :=
      inverse_image_length_unique g WU WV
        (Classical.choose_spec (inverse_image_length_exists hTV hTU g WU WV hWVcomp)) hlen1
    rw [hchoose]
  have hcastComp : ∀ {a b : ℤ} (h : a = b)
      (d : {Z : IntegralClosedSubstack SV //
        Z.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}),
      cast (congrArg (rationalChowGroup SV.X) h)
        ((rationalChowQuotientComparison SV hTV a).exists.choose
          (Submodule.Quotient.mk (Finsupp.single d (1 : ℚ)))) =
      (rationalChowQuotientComparison SV hTV b).exists.choose
        (Submodule.Quotient.mk (Finsupp.single
          ⟨d.1, by rw [← h]; exact d.2.1, by rw [← h]; exact d.2.2⟩ (1 : ℚ))) := by
    intro a b h d; cases h; rfl
  rw [rationalChowFlatPullback_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [FlatPullback_mkQ, Submodule.mapQ_apply]
  rw [flatPullbackCycleMap_apply, Finsupp.linearCombination_single, one_smul]
  rw [hbasis]
  exact (hcastComp (by simp : m = m + ((0 : ℕ) : ℤ)) ⟨WV, hWVdim, hm⟩).symm

/-- Any finite morphism of schemes over `Spec K` induces a proper morphism between their
associated separated finite-type Deligne–Mumford stacks. -/
theorem segreZero_repFin_proper_of_scheme_aux
    {K : Type u} [Field K] {X Y : Over (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map X.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map X.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map X.hom))))
    (hY : IsDeligneMumford (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Y.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Y.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Y.hom))))
    (f : X.left ⟶ Y.left) [IsFinite f]
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map X.hom)))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Y.hom))))
    (hp : p.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) :
    IsProperMorphismDMStacks hX hY p := by
  have hrep : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (W : Scheme.{u}) (e : yoneda.obj W ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left := by
    rw [hp]
    refine ⟨(schemeStack X.left).isGroupoid, (schemeStack Y.left).isGroupoid, fun T t => ?_⟩
    let τ : T ⟶ Y.left :=
      yoneda.preimage (homOfStrongTrans t ≫ eqToHom (AlgSpace.ofScheme_obj_obj Y.left))
    let W := Limits.pullback f τ
    let m : StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj X.left))
        (ofAlgSpace (AlgSpace.ofScheme.obj Y.left)) :=
      HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map f).hom
    have ht : yoneda.map τ = homOfStrongTrans t ≫ eqToHom (AlgSpace.ofScheme_obj_obj Y.left) :=
      yoneda.map_preimage _
    let p₁ : yoneda.obj W ⟶ (AlgSpace.ofScheme.obj X.left).obj :=
      yoneda.map (Limits.pullback.fst f τ) ≫ eqToHom (AlgSpace.ofScheme_obj_obj X.left).symm
    let p₂ : yoneda.obj W ⟶ yoneda.obj T := yoneda.map (Limits.pullback.snd f τ)
    have hp' : IsPullback p₁ p₂ (homOfStrongTrans m) (homOfStrongTrans t) := by
      have hp'' : IsPullback (yoneda.map (Limits.pullback.fst f τ))
          (yoneda.map (Limits.pullback.snd f τ)) (yoneda.map f) (yoneda.map τ) :=
        (CategoryTheory.IsPullback.of_hasPullback f τ).map yoneda
      refine CategoryTheory.IsPullback.of_iso hp'' (Iso.refl _)
        (eqToIso (AlgSpace.ofScheme_obj_obj X.left).symm) (Iso.refl _)
        (eqToIso (AlgSpace.ofScheme_obj_obj Y.left).symm) ?_ ?_ ?_ ?_
      · simp [p₁]
      · simp [p₂]
      · have hm : homOfStrongTrans m = (AlgSpace.ofScheme.map f).hom := by
          ext c x
          exact homOfStrongTrans_app m c x
        rw [hm, AlgSpace.ofScheme_map_hom]
        change yoneda.map f ≫ 𝟙 _ = 𝟙 _ ≫ yoneda.map f
        simp
      · rw [ht]
        simp
    have hP : IsAlgebraicSpace (yoneda.obj W) := by
      simpa only [AlgSpace.ofScheme_obj_obj] using (AlgSpace.ofScheme.obj W).property
    obtain ⟨R, eEq, hbase⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj X.left) (Y := AlgSpace.ofScheme.obj Y.left) (m := m)
      (T := T) (t := t) (P := yoneda.obj W)
      (hP := hP) (p₁ := p₁) (p₂ := p₂) hp'
    let e : yoneda.obj W ≅ R.space := eqToIso eEq.symm
    refine ⟨R, W, e, ?_⟩
    have hproj : yoneda.preimage (e.hom ≫ R.toBase) = Limits.pullback.snd f τ := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, hbase]
      simp [e, p₂]
    exact hproj.symm ▸ (inferInstance : IsFinite (Limits.pullback.snd f τ))
  exact ⟨isProperMorphismDMStacks_of_representable_finite_qc hX hY p hrep,
    isProperMorphismDMStacks_of_representable_finite_lft hX hY p hrep,
    isProperMorphismDMStacks_of_representable_finite_separated hX hY p hrep,
    isProperMorphismDMStacks_of_representable_finite_closed hX hY p hrep⟩

/-- A proper fiberwise equivalence with a proper quasi-inverse pushes forward the rational Chow
class of the whole integral closed substack to the whole class of the target. -/
theorem segreZero_wholeClass_pushforward_of_equiv_aux
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (ē : StackOver.Hom Y X) (hēEquiv : ē.left.IsFiberwiseEquiv)
    (hēProper : IsProperMorphismDMStacks hY hX ē)
    (e : StackOver.Hom X Y) (heEquiv : e.left.IsFiberwiseEquiv)
    (heProper : IsProperMorphismDMStacks hX hY e)
    (hcomp : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from e.left)) ≅
      𝟙 Y.X.toSchPseudofunctor))
    (n : ℤ) (hn : 0 ≤ n)
    (V : IntegralClosedSubstack Y) (hVtop : V.W.objects.prop = ⊤)
    (hVdim : V.dimension = WithBot.some (Int.toNat n : ℕ∞))
    (Z : IntegralClosedSubstack X) (hZtop : Z.W.objects.prop = ⊤)
    (hZdim : Z.dimension = WithBot.some (Int.toNat n : ℕ∞)) :
    chowProperPushforward K n hY hX ē hēProper
        ((rationalChowQuotientComparison Y hY n).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨V, hVdim, hn⟩ (1 : ℚ)))) =
      (rationalChowQuotientComparison X hX n).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZdim, hn⟩ (1 : ℚ))) := by
  let r : StackOver.Hom (V.W.toStackOver Y) (Z.W.toStackOver X) :=
    ClosedSubstack.liftOver V.W Z.W ē (fun _ _ => by rw [hZtop]; trivial)
  have hrcomp : (show V.W.toStack.toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor from r.left) ≫
      (show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        (Z.W.inclusionOver X).left) =
      (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (V.W.inclusionOver Y).left) ≫
      (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left) :=
    ClosedSubstack.lift_comp_inclusion Z.W
      (Pseudofunctor.StrongTrans.vcomp (V.W.inclusionOver Y).left ē.left)
      (fun _ _ => by rw [hZtop]; trivial)
  have hriso : Nonempty (((show V.W.toStack.toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor from
        r.left) ≫
        (show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (Z.W.inclusionOver X).left)) ≅
      ((show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left) ≫
        (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left))) :=
    ⟨eqToIso hrcomp⟩
  have hrProper : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties Y V)
      (closedSubstack_inherits_stack_properties X Z) r :=
    isProperMorphismDMStacks_of_closedSubstacks hY hX ē hēProper V.W Z.W
      (closedSubstack_inherits_stack_properties Y V)
      (closedSubstack_inherits_stack_properties X Z) r hriso
  have hrdense : @Dense (dmFiniteTypeProperStacks.points Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      {y | ∃ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points Z.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩)} := by
    have huniv : {y : dmFiniteTypeProperStacks.points Z.W.toStack |
        ∃ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points Z.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩)} =
        Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨b, rfl⟩ := Quot.exists_rep y
      have hEq : (ē.left.app ⟨Opposite.op b.S⟩).toFunctor.IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff ē.left).mp hēEquiv b.S
      have := hEq
      let y₀ : Y.X.toSchPseudofunctor.obj ⟨Opposite.op b.S⟩ :=
        (ē.left.app ⟨Opposite.op b.S⟩).toFunctor.objPreimage b.x.obj
      let iX : (ē.left.app ⟨Opposite.op b.S⟩).toFunctor.obj y₀ ≅ b.x.obj :=
        (ē.left.app ⟨Opposite.op b.S⟩).toFunctor.objObjPreimageIso b.x.obj
      let aObj : V.W.toStack.toSchPseudofunctor.obj ⟨Opposite.op b.S⟩ :=
        ⟨y₀, by rw [hVtop]; trivial⟩
      let a : StackFieldPoint V.W.toStack.toSchPseudofunctor :=
        ⟨b.S, b.isSpecOfField, aObj⟩
      refine ⟨a, ?_⟩
      let iZ : (r.left.app ⟨Opposite.op b.S⟩).toFunctor.obj a.x ≅ b.x :=
        ObjectProperty.isoMk _ iX
      exact (Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 b.S, 𝟙 b.S,
        ⟨(Z.W.toStack.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso iZ⟩⟩).symm
    rw [huniv]
    exact @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
  have hcyc := cyclePushforward_single_eq_single_of_isEquivalence hX hY e heEquiv heProper
    ē hēEquiv hcomp hēProper n V hVdim hn Z hZdim r hrProper hriso hrdense
  rw [chowProperPushforward_cycleClass hY hX ē hēProper n, hcyc]

end HodgeAtoms.Stack
