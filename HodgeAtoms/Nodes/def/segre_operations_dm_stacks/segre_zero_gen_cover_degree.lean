module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.integral_dm_stack_finite_normal_scheme_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_component_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_base_change_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_generic_coarse_degree_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_coarse_degree_finite
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_point_over_generic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_closed_substack_inclusion.spaceRep_closedSubstack_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso.space_rep_iso
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.AlgebraicGeometry.ResidueField
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite normal scheme cover of the integral closed substack `W` carries a positive
rational multiple of the class of `W` under proper pushforward: for `W` of dimension `m ≥ 0`
in `Y`, there are an integral scheme `Z` over `K`, a proper morphism `u : Z → Y` of stacks
obtained from a finite surjective scheme cover of `W` composed with the inclusion, the whole
integral closed substack of the stack of `Z`, also of dimension `m`, and a positive rational
number `a` such that `u_* [Z] = a • [W]` in the rational Chow group. -/
@[blueprint "segre_zero_gen_cover_degree"]
theorem segreZero_gen_cover_degree
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (m : ℤ) (hm : 0 ≤ m)
    (W : {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}) :
    ∃ (Z : Over (Spec (CommRingCat.of K))) (hZint : IsIntegral Z.left)
      (hTZ : IsDeligneMumford
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
      (p : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
        (W.val.W.toStackOver Y))
      (hp : IsFiniteSurjectiveSchemeCoverDMStack (W.val.W.toStackOver Y) Z p)
      (u : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) Y)
      (hu : IsProperMorphismDMStacks hTZ hY u)
      (hfac : u =
        (show StackOver.toOver
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ⟶
          StackOver.toOver Y from
          (show StackOver.toOver
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ⟶
            StackOver.toOver (W.val.W.toStackOver Y) from p) ≫
            (show StackOver.toOver (W.val.W.toStackOver Y) ⟶
              StackOver.toOver Y from W.val.W.inclusionOver Y)))
      (WZ : IntegralClosedSubstack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
      (hWZtop : WZ.W.objects.prop = ⊤)
      (hWZdim : WZ.dimension = WithBot.some (Int.toNat m : ℕ∞))
      (a : ℚ), 0 < a ∧
        chowProperPushforward K m hTZ hY u hu
          ((rationalChowQuotientComparison
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨WZ, hWZdim, hm⟩ (1 : ℚ)))) =
          a • ((rationalChowQuotientComparison Y hY m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)))) := by
  classical
  let Wwhole : IntegralClosedSubstack (W.val.W.toStackOver Y) :=
    wholeIntegralClosedSubstack Y W.val
  have hTw : IsDeligneMumford (W.val.W.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.val.W.toStackOver Y) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.val.W.toStackOver Y) :=
    ⟨Wwhole.isDeligneMumford, Wwhole.isSeparated, Wwhole.isFiniteType⟩
  have hWholeTw : Wwhole.W.objects.prop = ⊤ := ClosedSubstack.top_objects_prop _
  obtain ⟨Z, p, hZint, _hZnorm, hcover⟩ :=
    integralDMStack_exists_finiteNormalSchemeCover (W.val.W.toStackOver Y) Wwhole hWholeTw
  haveI : IsIntegral Z.left := hZint
  haveI : IsSeparated Z.hom := hcover.2.2.2.1
  haveI : LocallyOfFiniteType Z.hom := hcover.2.2.2.2.1
  haveI : QuasiCompact Z.hom := hcover.2.2.2.2.2.1
  have hTZ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) := by
    have hgood := @schemeStackOver_dm_ft (Spec (CommRingCat.of K)) Z
      inferInstance inferInstance inferInstance
    refine ⟨?_, ?_, ?_⟩
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.1
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.1
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.2
  have hpFinite : IsRepresentableWith
      (fun {Y : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Y ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Y), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left := by
    refine ⟨hcover.2.2.2.2.2.2.1.1, hcover.2.2.2.2.2.2.1.2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hcover.2.2.2.2.2.2.1.2.2 T t
    exact ⟨R, hR.2⟩
  have hpProper : IsProperMorphismDMStacks hTZ hTw p :=
    ⟨isProperMorphismDMStacks_of_representable_finite_qc hTZ hTw p hpFinite,
      isProperMorphismDMStacks_of_representable_finite_lft hTZ hTw p hpFinite,
      isProperMorphismDMStacks_of_representable_finite_separated hTZ hTw p hpFinite,
      isProperMorphismDMStacks_of_representable_finite_closed hTZ hTw p hpFinite⟩
  have hinclProper : IsProperMorphismDMStacks hTw hY (W.val.W.inclusionOver Y) :=
    closedSubstack_inclusionOver_isProper hY W.val.W hTw
  set u : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) Y :=
    (show StackOver.toOver
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ⟶
      StackOver.toOver Y from
      (show StackOver.toOver
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ⟶
        StackOver.toOver (W.val.W.toStackOver Y) from p) ≫
        (show StackOver.toOver (W.val.W.toStackOver Y) ⟶
          StackOver.toOver Y from W.val.W.inclusionOver Y)) with hu_def
  have hu : IsProperMorphismDMStacks hTZ hY u :=
    dmStackProperComposition hTZ hTw hY p (W.val.W.inclusionOver Y) hpProper hinclProper
  obtain ⟨D, rD, hDdim, hcommD, hdenseD⟩ :=
    finiteCover_componentLift (W.val.W.toStackOver Y) hTw Z p hcover hTZ hpProper Wwhole
  have hWZdim : D.dimension = WithBot.some (Int.toNat m : ℕ∞) := by
    have h1 : Wwhole.dimension = W.val.dimension := rfl
    rw [hDdim, h1]
    exact W.2.1
  have hDtop : D.W.objects.prop = ⊤ := by
    obtain ⟨WZs, hWZstop, hWZsdim⟩ :=
      chowSchemeCover_single_schemeWholeSubstack Z.left hcover.2.2.2.1
        hcover.2.2.2.2.1 hcover.2.2.2.2.2.1
    have hle : D.W ≤ WZs.W := by
      refine ClosedSubstack.le_iff.mpr ?_
      intro T x _hx
      rw [hWZstop]
      trivial
    have hdimle : WZs.dimension ≤ D.dimension := by
      rw [hWZsdim, hWZdim]
      obtain ⟨UW, uw, het, hsj⟩ := Wwhole.etaleAtlas_exists
      have hdimUW : topologicalKrullDim UW = Wwhole.dimension :=
        Wwhole.dimension_eq_atlas UW uw het hsj
      obtain ⟨R, hR⟩ := hcover.2.2.2.2.2.2.1.2.2 UW
        (Pseudofunctor.StrongTrans.vcomp uw (Wwhole.W.inclusionOver _).left)
      obtain ⟨_hRrep, S, e, hOfR⟩ := hR
      haveI : IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := hOfR
      have hSle : topologicalKrullDim S ≤ topologicalKrullDim UW :=
        (yoneda.preimage (e.hom ≫ R.toBase)).topologicalKrullDim_le
      have hCle := finite_cover_base_change_points_dimension
        (W.val.W.toStackOver Y) hTw Z p hcover hTZ Wwhole UW uw het hsj S R e
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X) :=
        dmFiniteTypeProperStacks.pointsTopology _
      have hhomeo : topologicalKrullDim (dmFiniteTypeProperStacks.points
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X) =
          topologicalKrullDim Z.left :=
        (IsHomeomorph.topologicalKrullDim_eq _
          (isHomeomorph_stackPointsOfScheme_id Z.left)).symm
      have hchooseWhole : Classical.choose (exists_continuous_points_map_mk
          (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left) = Wwhole.W.pointsMap := by
        funext y
        obtain ⟨a, rfl⟩ := Quot.exists_rep y
        have ha := (Classical.choose_spec (exists_continuous_points_map_mk
          (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)).2 a
        rw [ha]
        rfl
      have hCuniv : ((Classical.choose (exists_continuous_points_map_mk p.left)) ⁻¹'
          Set.range (Classical.choose (exists_continuous_points_map_mk
            (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)) :
          Set (dmFiniteTypeProperStacks.points
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)) = Set.univ := by
        rw [hchooseWhole]
        have hsurj := ClosedSubstack.pointsMap_surjective_of_objects_top Wwhole.W hWholeTw
        apply Set.eq_univ_of_forall
        intro y
        obtain ⟨x, hx⟩ := hsurj ((Classical.choose (exists_continuous_points_map_mk p.left)) y)
        exact ⟨x, hx⟩
      rw [← hhomeo]
      calc topologicalKrullDim (dmFiniteTypeProperStacks.points
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
          = topologicalKrullDim (((Classical.choose (exists_continuous_points_map_mk p.left)) ⁻¹'
              Set.range (Classical.choose (exists_continuous_points_map_mk
                (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left))) :
              Set (dmFiniteTypeProperStacks.points
                (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)) := by
            rw [hCuniv]
            exact (IsHomeomorph.topologicalKrullDim_eq _
              (Homeomorph.isHomeomorph (Homeomorph.Set.univ (X :=
                dmFiniteTypeProperStacks.points
                  (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)))).symm
        _ ≤ topologicalKrullDim S := hCle
        _ ≤ topologicalKrullDim UW := hSle
        _ = Wwhole.dimension := hdimUW
        _ = WithBot.some (Int.toNat m : ℕ∞) := by
            have h1 : Wwhole.dimension = W.val.dimension := rfl
            rw [h1]
            exact W.2.1
    have hfin : WZs.dimension < ⊤ := by
      refine hdimle.trans_lt ?_
      rw [hWZdim]
      exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
    have hDeq : D = WZs := closedSubstack_eq_of_le_of_dimension_le D WZs hle hfin hdimle
    rw [hDeq]
    exact hWZstop
  let φ : StackInGroupoids.Hom D.W.toStack Y.X :=
    Pseudofunctor.StrongTrans.vcomp (D.W.inclusionOver _).left u.left
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : D.W.toStack.toSchPseudofunctor.obj T),
      W.val.W.objects.prop T ((φ.app T).toFunctor.obj w) := by
    intro T w
    exact ((p.left.app T).toFunctor.obj w.obj).property
  let r₁ : StackOver.Hom
      (D.W.toStackOver (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
      (W.val.W.toStackOver Y) := D.W.liftOver W.val.W u hmem
  have hcomm₁ : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
        W.val.W.toStack.toSchPseudofunctor from r₁.left) ≫
      (show W.val.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (W.val.W.inclusionOver Y).left)) ≅
    (show D.W.toStack.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor from
      (D.W.inclusionOver _).left) ≫
      (show (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor ⟶
        Y.X.toSchPseudofunctor from u.left)) :=
    ⟨eqToIso (W.val.W.lift_comp_inclusion φ hmem)⟩
  have hr₁ : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties _ D)
      (closedSubstack_inherits_stack_properties Y W.val) r₁ :=
    isProperMorphismDMStacks_of_closedSubstacks hTZ hY u hu D.W W.val.W
      (closedSubstack_inherits_stack_properties _ D)
      (closedSubstack_inherits_stack_properties Y W.val) r₁ hcomm₁
  have hdense₁ : @Dense (dmFiniteTypeProperStacks.points W.val.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.val.W.toStack)
      {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points W.val.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r₁.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    obtain ⟨z, η, hzmap, hηgeneric⟩ := finiteCover_point_overGeneric
      (W.val.W.toStackOver Y) hTw Z p hcover hTZ hpProper Wwhole
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.val.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Wwhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.val.W.toStackOver Y).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.val.W.toStackOver Y).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (Wwhole.W.toStackOver (W.val.W.toStackOver Y)).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.val.W.toStackOver Y).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (Wwhole.W.toStackOver (W.val.W.toStackOver Y)).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    obtain ⟨ι, hιclosed, hιspec⟩ := W.val.W.exists_isClosedEmbedding_points
    have hchooseW : Classical.choose (exists_continuous_points_map_mk
        (W.val.W.inclusionOver Y).left) = ι := by
      funext y
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      have ha := (Classical.choose_spec (exists_continuous_points_map_mk
        (W.val.W.inclusionOver Y).left)).2 a
      have hb := hιspec a
      have hsnd : (Quot.mk _ ⟨a.S, a.isSpecOfField,
            ((W.val.W.inclusionOver Y).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
          dmFiniteTypeProperStacks.points Y.X) =
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ :=
        Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
      exact ha.trans (hsnd.trans hb.symm)
    have hchooseWhole : Classical.choose (exists_continuous_points_map_mk
        (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left) = Wwhole.W.pointsMap := by
      funext y
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      have ha := (Classical.choose_spec (exists_continuous_points_map_mk
        (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)).2 a
      rw [ha]
      rfl
    have hηWgen : @closure _ (dmFiniteTypeProperStacks.pointsTopology W.val.W.toStack)
        {Quot.mk _ ⟨(Quot.out η).S, (Quot.out η).isSpecOfField, (Quot.out η).x.obj⟩} =
        Set.univ := by
      let fWwhole := Classical.choose (exists_continuous_points_map_mk
          (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)
      have hcont : Continuous fWwhole :=
        (Classical.choose_spec (exists_continuous_points_map_mk
          (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)).1
      have hsub : fWwhole '' closure {η} ⊆ closure (fWwhole '' {η}) :=
        image_closure_subset_closure_image hcont
      have hsub' : Set.range fWwhole ⊆ closure {fWwhole η} := by
        intro y hy
        obtain ⟨x, rfl⟩ := hy
        have hx : x ∈ closure ({η} : Set _) := by rw [hηgeneric]; trivial
        have hfx := hsub ⟨x, hx, rfl⟩
        have hsub_img : fWwhole '' {η} ⊆ {fWwhole η} := by
          rintro _ ⟨w, hw, rfl⟩
          rw [Set.mem_singleton_iff.mp hw]
          rfl
        exact closure_mono hsub_img hfx
      have hrange : Set.range fWwhole = Set.univ := by
        rw [show fWwhole = Wwhole.W.pointsMap from hchooseWhole]
        exact Set.range_eq_univ.mpr
          (ClosedSubstack.pointsMap_surjective_of_objects_top Wwhole.W hWholeTw)
      rw [hrange] at hsub'
      have hηW : (Quot.mk _ ⟨(Quot.out η).S, (Quot.out η).isSpecOfField, (Quot.out η).x.obj⟩ :
          dmFiniteTypeProperStacks.points W.val.W.toStack) = fWwhole η := by
        conv_rhs => rw [← Quot.out_eq η]
        rw [show fWwhole = Wwhole.W.pointsMap from hchooseWhole]
        rfl
      rw [← hηW] at hsub'
      exact Set.eq_univ_of_forall (fun y => hsub' (Set.mem_univ y))
    have hzD : D.W.objects.prop ⟨op (Quot.out z).S⟩ (Quot.out z).x := by
      rw [hDtop]
      trivial
    have hηmem : (Quot.mk _ ⟨(Quot.out η).S, (Quot.out η).isSpecOfField, (Quot.out η).x.obj⟩ :
        dmFiniteTypeProperStacks.points W.val.W.toStack) ∈
        {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points W.val.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r₁.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
      refine ⟨⟨(Quot.out z).S, (Quot.out z).isSpecOfField, ⟨(Quot.out z).x, hzD⟩⟩, ?_⟩
      apply hιclosed.isEmbedding.injective
      rw [← hchooseW]
      have hfacApp : ((W.val.W.inclusionOver Y).left.app ⟨op (Quot.out z).S⟩).toFunctor.obj
            ((r₁.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj ⟨(Quot.out z).x, hzD⟩) =
          (u.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj (Quot.out z).x := by
        have h := W.val.W.lift_comp_inclusion φ hmem
        have h2 := congrArg (fun ψ :
            D.W.toStack.toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor =>
          (ψ.app ⟨op (Quot.out z).S⟩).toFunctor.obj ⟨(Quot.out z).x, hzD⟩) h
        exact h2
      have huApp : (u.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj (Quot.out z).x =
          ((W.val.W.inclusionOver Y).left.app ⟨op (Quot.out z).S⟩).toFunctor.obj
            ((p.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj (Quot.out z).x) := rfl
      have e1 : (Classical.choose (exists_continuous_points_map_mk
            (W.val.W.inclusionOver Y).left))
          (Quot.mk _ ⟨(Quot.out z).S, (Quot.out z).isSpecOfField,
            (r₁.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj ⟨(Quot.out z).x, hzD⟩⟩) =
          Quot.mk _ ⟨(Quot.out z).S, (Quot.out z).isSpecOfField,
            ((W.val.W.inclusionOver Y).left.app ⟨op (Quot.out z).S⟩).toFunctor.obj
              ((p.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj (Quot.out z).x)⟩ := by
        have h := (Classical.choose_spec (exists_continuous_points_map_mk
          (W.val.W.inclusionOver Y).left)).2
          ⟨(Quot.out z).S, (Quot.out z).isSpecOfField,
            (r₁.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj ⟨(Quot.out z).x, hzD⟩⟩
        dsimp only at h
        rw [h]
        exact congrArg
          (fun t : Y.X.toSchPseudofunctor.obj ⟨op (Quot.out z).S⟩ =>
            (Quot.mk _ ⟨(Quot.out z).S, (Quot.out z).isSpecOfField, t⟩ :
              dmFiniteTypeProperStacks.points Y.X))
          (hfacApp.trans huApp)
      have e3 : (Classical.choose (exists_continuous_points_map_mk
            (W.val.W.inclusionOver Y).left))
          (Quot.mk _ ⟨(Quot.out η).S, (Quot.out η).isSpecOfField, (Quot.out η).x.obj⟩) =
          (Classical.choose (exists_continuous_points_map_mk
            (W.val.W.inclusionOver Y).left))
          (Classical.choose (exists_continuous_points_map_mk p.left) z) := by
        have h1 := (Classical.choose_spec (exists_continuous_points_map_mk
          (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)).2 (Quot.out η)
        dsimp only at h1
        have h1' : Classical.choose (exists_continuous_points_map_mk
              (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left) η =
            Quot.mk _ ⟨(Quot.out η).S, (Quot.out η).isSpecOfField,
              ((Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left.app
                ⟨op (Quot.out η).S⟩).toFunctor.obj (Quot.out η).x⟩ :=
          (congrArg (Classical.choose (exists_continuous_points_map_mk
            (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)) (Quot.out_eq η)).symm.trans h1
        exact congrArg _ (h1'.symm.trans hzmap.symm)
      have e4 : (Classical.choose (exists_continuous_points_map_mk p.left)) z =
          Quot.mk _ ⟨(Quot.out z).S, (Quot.out z).isSpecOfField,
            (p.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj (Quot.out z).x⟩ := by
        have hspec := (Classical.choose_spec (exists_continuous_points_map_mk p.left)).2
          (Quot.out z)
        dsimp only at hspec
        conv_lhs => rw [← Quot.out_eq z]
        exact hspec
      have e5 : (Classical.choose (exists_continuous_points_map_mk
            (W.val.W.inclusionOver Y).left))
          (Quot.mk _ ⟨(Quot.out z).S, (Quot.out z).isSpecOfField,
            (p.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj (Quot.out z).x⟩) =
          Quot.mk _ ⟨(Quot.out z).S, (Quot.out z).isSpecOfField,
            ((W.val.W.inclusionOver Y).left.app ⟨op (Quot.out z).S⟩).toFunctor.obj
              ((p.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj (Quot.out z).x)⟩ := by
        have hspec := (Classical.choose_spec (exists_continuous_points_map_mk
          (W.val.W.inclusionOver Y).left)).2
          ⟨(Quot.out z).S, (Quot.out z).isSpecOfField,
            (p.left.app ⟨op (Quot.out z).S⟩).toFunctor.obj (Quot.out z).x⟩
        dsimp only at hspec
        exact hspec
      exact (e3.trans (congrArg _ e4)).trans (e5.trans e1.symm)
    have hScl : @closure _ (dmFiniteTypeProperStacks.pointsTopology W.val.W.toStack)
        {Quot.mk _ ⟨(Quot.out η).S, (Quot.out η).isSpecOfField, (Quot.out η).x.obj⟩} ⊆
        @closure _ (dmFiniteTypeProperStacks.pointsTopology W.val.W.toStack)
        {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points W.val.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r₁.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} :=
      closure_mono (Set.singleton_subset_iff.mpr hηmem)
    rw [hηWgen] at hScl
    exact dense_iff_closure_eq.mpr ((hScl.antisymm (Set.subset_univ _)).symm)
  have hgenfin : ∃ (F : Type u) (hF : Field F)
      (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) W.val.W.toStack),
      closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ ∧
      ∃ (R : SpaceRep r₁.left rV) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
    let Pfin : BaseHomProperty.{u} :=
      fun {Y : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Y ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Y), IsFinite (yoneda.preimage (e.hom ≫ q))
    have compPfin : ∀ {F G H : SchPseudofunctor.{u}} (f : F.StrongTrans G)
        (g : G.StrongTrans H), IsGroupoidValued F → IsGroupoidValued H →
        IsRepresentableWith Pfin f → IsRepresentableWith Pfin g →
        IsRepresentableWith Pfin (f.vcomp g) := by
      intro F G H f g hF hH hf hg
      refine ⟨hF, hH, fun T t => ?_⟩
      obtain ⟨Rg, hRg⟩ := hg.2.2 T t
      obtain ⟨U, eU, hfinU⟩ := hRg
      obtain ⟨Q, φ, hQbase, hQpull⟩ := spaceRep_vcomp_of_representable f g t hf Rg
      obtain ⟨W, k, q, hpull, hqP⟩ := hQpull U eU.hom
      obtain ⟨U', e', hfin'⟩ := hqP
      haveI : IsIso eU.hom := inferInstance
      haveI : IsIso k := hpull.isIso_fst_of_isIso
      refine ⟨Q, U', e' ≪≫ asIso k, ?_⟩
      have hpre : yoneda.preimage ((e' ≪≫ asIso k).hom ≫ Q.toBase) =
          yoneda.preimage (e'.hom ≫ q) ≫ yoneda.preimage (eU.hom ≫ Rg.toBase) := by
        apply yoneda.map_injective
        simp only [Functor.map_preimage, Functor.map_comp, Iso.trans_hom, asIso_hom, hQbase,
          Category.assoc]
        rw [← Category.assoc k φ, hpull.w, Category.assoc]
      rw [hpre]
      haveI : IsFinite (yoneda.preimage (e'.hom ≫ q)) := hfin'
      haveI : IsFinite (yoneda.preimage (eU.hom ≫ Rg.toBase)) := hfinU
      infer_instance
    have hinclW : IsRepresentableWith Pfin (W.val.W.inclusionOver Y).left :=
      ClosedSubstack.inclusionOver_finite Y W.val.W
    have hinclD : IsRepresentableWith Pfin (D.W.inclusionOver _).left :=
      ClosedSubstack.inclusionOver_finite _ D.W
    have hcomp1 : IsRepresentableWith Pfin (p.left.vcomp (W.val.W.inclusionOver Y).left) :=
      compPfin p.left _ hpFinite.1 hinclW.2.1 hpFinite hinclW
    have huRep : IsRepresentableWith Pfin u.left := hcomp1
    have hcomp2 : IsRepresentableWith Pfin ((D.W.inclusionOver _).left.vcomp u.left) :=
      compPfin _ u.left hinclD.1 huRep.2.1 hinclD huRep
    obtain ⟨e1⟩ := hcomm₁
    have hr1comp : IsRepresentableWith Pfin (r₁.left.vcomp (W.val.W.inclusionOver Y).left) := by
      refine ⟨hinclD.1, hinclW.2.1, fun T t => ?_⟩
      obtain ⟨R, hR⟩ := hcomp2.2.2 T t
      exact SpaceRep.iso_congr e1.symm R hR
    have hr1RepAt : ∀ (F : Type u) [Field F]
        (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) W.val.W.toStack),
        ∃ (R : SpaceRep r₁.left t) (U : Scheme.{u}) (e : yoneda.obj U ≅ R.space),
          IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
      intro F _ t
      obtain ⟨R', hR'⟩ := hr1comp.2.2 (Spec (CommRingCat.of F))
        (t.vcomp (W.val.W.inclusionOver Y).left)
      obtain ⟨U, eU, hfinU⟩ := hR'
      obtain ⟨R, e, he⟩ := (spaceRep_closedSubstack_inclusion W.val.W r₁ t).2 R'
      refine ⟨R, U, eU ≪≫ e.symm, ?_⟩
      have heq : (eU ≪≫ e.symm).hom ≫ R.toBase = eU.hom ≫ R'.toBase := by
        rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, he]
      rw [heq]
      exact hfinU
    obtain ⟨z, η, hzmap, hηgeneric⟩ := finiteCover_point_overGeneric
      (W.val.W.toStackOver Y) hTw Z p hcover hTZ hpProper Wwhole
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.val.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Wwhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.val.W.toStackOver Y).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.val.W.toStackOver Y).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (Wwhole.W.toStackOver (W.val.W.toStackOver Y)).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hchooseWhole : Classical.choose (exists_continuous_points_map_mk
        (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left) = Wwhole.W.pointsMap := by
      funext y
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      have ha := (Classical.choose_spec (exists_continuous_points_map_mk
        (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)).2 a
      rw [ha]
      rfl
    have hηWgen : @closure _ (dmFiniteTypeProperStacks.pointsTopology W.val.W.toStack)
        {Quot.mk _ ⟨(Quot.out η).S, (Quot.out η).isSpecOfField, (Quot.out η).x.obj⟩} =
        Set.univ := by
      let fWwhole := Classical.choose (exists_continuous_points_map_mk
          (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)
      have hcont : Continuous fWwhole :=
        (Classical.choose_spec (exists_continuous_points_map_mk
          (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)).1
      have hsub : fWwhole '' closure {η} ⊆ closure (fWwhole '' {η}) :=
        image_closure_subset_closure_image hcont
      have hsub' : Set.range fWwhole ⊆ closure {fWwhole η} := by
        intro y hy
        obtain ⟨x, rfl⟩ := hy
        have hx : x ∈ closure ({η} : Set _) := by rw [hηgeneric]; trivial
        have hfx := hsub ⟨x, hx, rfl⟩
        have hsub_img : fWwhole '' {η} ⊆ {fWwhole η} := by
          rintro _ ⟨w, hw, rfl⟩
          rw [Set.mem_singleton_iff.mp hw]
          rfl
        exact closure_mono hsub_img hfx
      have hrange : Set.range fWwhole = Set.univ := by
        rw [show fWwhole = Wwhole.W.pointsMap from hchooseWhole]
        exact Set.range_eq_univ.mpr
          (ClosedSubstack.pointsMap_surjective_of_objects_top Wwhole.W hWholeTw)
      rw [hrange] at hsub'
      have hηW : (Quot.mk _ ⟨(Quot.out η).S, (Quot.out η).isSpecOfField, (Quot.out η).x.obj⟩ :
          dmFiniteTypeProperStacks.points W.val.W.toStack) = fWwhole η := by
        conv_rhs => rw [← Quot.out_eq η]
        rw [show fWwhole = Wwhole.W.pointsMap from hchooseWhole]
        rfl
      rw [← hηW] at hsub'
      exact Set.eq_univ_of_forall (fun y => hsub' (Set.mem_univ y))
    obtain ⟨F, hFfield, ⟨eF⟩⟩ := (Quot.out η).isSpecOfField
    letI : Field F := hFfield.toField
    have mkHom : ∀ {Z' : StackInGroupoids.{u}} (S : Scheme.{u})
        (x : Z'.toSchPseudofunctor.obj ⟨op S⟩),
        ∃ ψ : StackInGroupoids.Hom (schemeStack S) Z',
          Nonempty ((ψ.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) ≅ x) :=
      fun {Z'} S x =>
        ⟨(StackInGroupoids.yonedaEquiv S Z').inverse.obj x,
          ⟨(Cat.Hom.toNatIso (Z'.toSchPseudofunctor.mapId _)).app x⟩⟩
    obtain ⟨ψ₀, ⟨eψ₀⟩⟩ := mkHom (Quot.out η).S (Quot.out η).x
    let rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) W.val.W.toStack :=
      (HodgeAtoms.schemeStackMap eF.inv).vcomp
        (ψ₀.vcomp (Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left)
    have hpoint : StackPoints.ofScheme rV (IsLocalRing.closedPoint F) =
        Quot.mk _ ⟨(Quot.out η).S, (Quot.out η).isSpecOfField, (Quot.out η).x.obj⟩ := by
      have hofObj_eq : ∀ {T : Scheme.{u}} (hT : IsSpecOfField T)
          (x : W.val.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) (t : T),
          StackPoints.ofObj x t = Quot.mk _ ⟨T, hT, x⟩ := by
        intro T hT x t
        dsimp only [StackPoints.ofObj]
        apply Quot.sound
        exact ⟨Spec (T.residueField t),
          ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, T.fromSpecResidueField t,
          ⟨(Cat.Hom.toNatIso (W.val.W.toStack.toSchPseudofunctor.mapId _)).app _⟩⟩
      refine (hofObj_eq ⟨F, hFfield, ⟨Iso.refl _⟩⟩ _ _).trans ?_
      apply Quot.sound
      refine ⟨Spec (CommRingCat.of F), ⟨F, hFfield, ⟨Iso.refl _⟩⟩, 𝟙 _, eF.inv, ⟨?_⟩⟩
      have c1 : (rV.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of F) ⟶
              Spec (CommRingCat.of F))) from ⟨⟨𝟙 _⟩⟩) ≅
          ((W.val.W.toStack.toSchPseudofunctor.map eF.inv.op.toLoc).toFunctor.obj
            (Quot.out η).x.obj) := by
        have natψ := (Cat.Hom.toNatIso (ψ₀.naturality eF.inv.op.toLoc)).app
          (show ULift.{u + 1} (Discrete ((Quot.out η).S ⟶ (Quot.out η).S)) from ⟨⟨𝟙 _⟩⟩)
        exact ((Wwhole.W.inclusionOver (W.val.W.toStackOver Y)).left.app
          ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.mapIso
          (natψ.trans
            ((Wwhole.W.toStack.toSchPseudofunctor.map eF.inv.op.toLoc).toFunctor.mapIso eψ₀))
      have c2 := (Cat.Hom.toNatIso (W.val.W.toStack.toSchPseudofunctor.mapId
        ⟨op (Spec (CommRingCat.of F))⟩)).app
        ((rV.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of F) ⟶
            Spec (CommRingCat.of F))) from ⟨⟨𝟙 _⟩⟩))
      exact c2.trans c1
    have hgenclosure : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} =
        Set.univ := by
      rw [hpoint]
      exact hηWgen
    obtain ⟨R, U, eU, hfinU⟩ := hr1RepAt F rV
    exact ⟨F, inferInstance, rV, hgenclosure, R, U, eU, hfinU⟩
  obtain ⟨V, r', d, _hr'proper, hcomm', hdense', hdeg', hformula', _hzero'⟩ :=
    cyclePushforward_single_spec hTZ hY u hu m ⟨D, hWZdim, hm⟩
  obtain ⟨i1⟩ := hcomm'
  obtain ⟨i2⟩ := hcomm₁
  have hcomm'' : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from r'.left) ≫
      (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (V.W.inclusionOver Y).left)) ≅
    (show D.W.toStack.toSchPseudofunctor ⟶ W.val.W.toStack.toSchPseudofunctor from
      r₁.left) ≫
      (show W.val.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (W.val.W.inclusionOver Y).left)) := ⟨i1.trans i2.symm⟩
  have hVW : V = W.val := reducedImage_unique D V W.val r' r₁ hcomm'' hdense' hdense₁
  subst hVW
  obtain ⟨d₀, hdeg₀⟩ := flatProperGenericCoarseDegreeExists D W.val r₁ hr₁ hdense₁
  have hd'eq : d = d₀ := HasCoarseDegree.unique hcomm'' hdeg' hdeg₀
  obtain ⟨F, hF, rV, hgen, hrep⟩ := hgenfin
  letI : Field F := hF
  obtain ⟨A, B, g, hA, hB, hdg, f, jA, jB, hfdense, hπf, -, -, -, -, hjA, -, hjB, -, hgcomm,
    hdeq⟩ := hdeg₀
  haveI : IsIntegral A := hA
  haveI : IsIntegral B := hB
  letI : Algebra B.functionField A.functionField :=
    (Scheme.Hom.functionFieldMap g).hom.toAlgebra
  have hfin : Module.Finite B.functionField A.functionField :=
    genericCoarseDegreeFinite D W.val r₁ hr₁ hdense₁ (by rw [hWZdim, W.2.1]) A B g hA hB hdg f
      jA jB hfdense hπf hjA hjB hgcomm d₀ hdeq F rV hgen hrep
  have hdpos : 0 < d₀ := by
    rw [← hdeq]
    exact Module.finrank_pos
  refine ⟨Z, hZint, hTZ, p, hcover, u, hu, hu_def.symm, D, hDtop, hWZdim,
    (d : ℚ) * (genericStabilizerOrder Y W.val : ℚ) /
      (genericStabilizerOrder
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) D : ℚ), ?_, ?_⟩
  · refine div_pos (mul_pos ?_ ?_) ?_
    · exact Nat.cast_pos.mpr (hd'eq.symm ▸ hdpos)
    · exact Nat.cast_pos.mpr (genericStabilizerOrder_pos Y W.val)
    · exact Nat.cast_pos.mpr (genericStabilizerOrder_pos _ D)
  · have hform := hformula' W.2
    rw [chowProperPushforward_cycleClass hTZ hY u hu m
      (Finsupp.single ⟨D, hWZdim, hm⟩ (1 : ℚ)), hform, ← Finsupp.smul_single_one]
    simp only [← Submodule.mkQ_apply, map_smul]

end HodgeAtoms.Stack
