module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.closed_pushforward_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.fund_push_decomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_witness_atlas_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast

/-!
# The fundamental class of a closed substack as a pushforward

The fundamental class of a closed substack, possibly not reduced, is the pushforward of the
fundamental class of the substack considered as a stack of its own.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option autoImplicit false

universe u

/-- Closed substacks contained in `Q` are compared by comparing their inverse images in `Q`. -/
theorem ClosedSubstack.le_of_inverseImage_inclusion_le {B : Scheme.{u}} {X : StackOver B}
    {Q A C : ClosedSubstack X.X} (hA : A ≤ Q)
    (h : A.inverseImage (Q.inclusionOver X).left ≤ C.inverseImage (Q.inclusionOver X).left) :
    A ≤ C := by
  refine ClosedSubstack.le_iff.mpr fun T y hy => ?_
  have h1 : (A.inverseImage (Q.inclusionOver X).left).objects.prop T
      ⟨y, ClosedSubstack.le_iff.mp hA T y hy⟩ :=
    (ClosedSubstack.mem_inverseImage_iff A _ T _).mpr hy
  exact (ClosedSubstack.mem_inverseImage_iff C _ T _).mp (ClosedSubstack.le_iff.mp h T _ h1)

/-- Taking inverse images preserves inclusions of closed substacks. -/
theorem ClosedSubstack.inverseImage_le_inverseImage {Y Z : StackInGroupoids.{u}}
    {A C : ClosedSubstack Z} (f : StackInGroupoids.Hom Y Z) (h : A ≤ C) :
    A.inverseImage f ≤ C.inverseImage f := by
  refine ClosedSubstack.le_iff.mpr fun T y hy => ?_
  rw [ClosedSubstack.mem_inverseImage_iff] at hy ⊢
  exact ClosedSubstack.le_iff.mp h _ _ hy

/-- An integral closed substack `w` of a closed substack `Q` of `X` is the inverse image of an
integral closed substack `V` of `X` contained in `Q`, of the same dimension, and the class of `w`
pushes forward to that of `V`. -/
theorem exists_integralClosedSubstack_of_closedSubstack {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (Q : ClosedSubstack X.X) (hQ : IsSeparatedDMFiniteType (Q.toStackOver X))
    (hp : IsProperMorphismDMStacks hQ hX (Q.inclusionOver X))
    (w : IntegralClosedSubstack (Q.toStackOver X)) :
    ∃ V : IntegralClosedSubstack X, V.dimension = w.dimension ∧ V.W ≤ Q ∧
      w.W = V.W.inverseImage (Q.inclusionOver X).left ∧
      ∀ k : ℤ, w.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k →
        chowProperPushforward K k hQ hX (Q.inclusionOver X) hp
            (closedSubstackFundamentalChowClass (Q.toStackOver X) hQ w.W k) =
          closedSubstackFundamentalChowClass X hX V.W k := by
  have key : ∀ k : ℤ, w.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k →
      ∃ V : IntegralClosedSubstack X, V.dimension = w.dimension ∧ V.W ≤ Q ∧
        w.W = V.W.inverseImage (Q.inclusionOver X).left ∧
        chowProperPushforward K k hQ hX (Q.inclusionOver X) hp
            (closedSubstackFundamentalChowClass (Q.toStackOver X) hQ w.W k) =
          closedSubstackFundamentalChowClass X hX V.W k := by
    intro k hk
    obtain ⟨V, hVdim, e, he, ⟨eg⟩, hpush⟩ :=
      chowProperPushforward_closedImmersion_integralClass hQ hX (Q.inclusionOver X)
        Q.isClosedImmersion hp w k hk
    have hiso : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : w.W.toStack.toSchPseudofunctor.obj T),
        Nonempty (((e.left.app T).toFunctor.obj x).obj ≅ x.obj.obj) := fun T x =>
      ⟨⟨(eg.hom.as.app T).toNatTrans.app x, (eg.inv.as.app T).toNatTrans.app x,
        congrArg (fun m => (m.as.app T).toNatTrans.app x) eg.hom_inv_id,
        congrArg (fun m => (m.as.app T).toNatTrans.app x) eg.inv_hom_id⟩⟩
    have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : X.X.toSchPseudofunctor.obj T),
        V.W.objects.prop T y → ∃ x : w.W.toStack.toSchPseudofunctor.obj T,
          Nonempty (x.obj.obj ≅ y) := by
      intro T y hy
      haveI : (e.left.app T).toFunctor.IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he T.as.unop
      let y' : V.W.toStack.toSchPseudofunctor.obj T := ⟨y, hy⟩
      let x := (e.left.app T).toFunctor.objPreimage y'
      obtain ⟨i⟩ := hiso T x
      let j : ((e.left.app T).toFunctor.obj x).obj ≅ y :=
        ((V.W.inclusionOver X).left.app T).toFunctor.mapIso
          ((e.left.app T).toFunctor.objObjPreimageIso y')
      exact ⟨x, ⟨i.symm ≪≫ j⟩⟩
    refine ⟨V, hVdim.trans hk.1.symm, ?_, ?_, hpush⟩
    · refine ClosedSubstack.le_iff.mpr fun T y hy => ?_
      obtain ⟨x, ⟨i⟩⟩ := hmem T y hy
      haveI := Q.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      exact (Q.objects.prop T).prop_of_iso i x.obj.property
    · apply le_antisymm
      · refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
        refine (ClosedSubstack.mem_inverseImage_iff V.W _ T x).mpr ?_
        obtain ⟨i⟩ := hiso T ⟨x, hx⟩
        haveI := V.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
        exact (V.W.objects.prop T).prop_of_iso i ((e.left.app T).toFunctor.obj ⟨x, hx⟩).property
      · refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
        replace hx := (ClosedSubstack.mem_inverseImage_iff V.W _ T x).mp hx
        obtain ⟨x', ⟨i⟩⟩ := hmem T _ hx
        haveI := w.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
        obtain ⟨h1, h2⟩ := isClosedImmersion_fibrewise_fullyFaithful (Q.inclusionOver X).left
          Q.isClosedImmersion T.as.unop
        let F := ((Q.inclusionOver X).left.app T).toFunctor
        haveI : F.Faithful := h1
        haveI : F.Full := h2
        let i' : F.obj x'.obj ≅ F.obj x := i
        exact (w.W.objects.prop T).prop_of_iso (F.preimageIso i') x'.property
  obtain ⟨n, hn⟩ := integralClosedSubstack_dimension_eq_natCast w
  obtain ⟨V, hVdim, hVQ, hwV, -⟩ := key n ⟨by simpa using hn, Int.natCast_nonneg n⟩
  refine ⟨V, hVdim, hVQ, hwV, fun k hk => ?_⟩
  obtain ⟨V', -, hVQ', hwV', hpush⟩ := key k hk
  have hVV : V'.W = V.W :=
    le_antisymm (ClosedSubstack.le_of_inverseImage_inclusion_le hVQ' (hwV'.symm.trans hwV).le)
      (ClosedSubstack.le_of_inverseImage_inclusion_le hVQ (hwV.symm.trans hwV').le)
  rw [hpush, hVV]

/-- The image of the generic point: a scheme point of `Q` whose image in `X` is the generic point
of an integral closed substack `Z ≤ Q` is the generic point of the inverse image of `Z` in `Q`. -/
theorem isSubstackGenericPointImage_inverseImage {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (Q : ClosedSubstack X.X) (Z : IntegralClosedSubstack X) (hZ : Z.W ≤ Q)
    (w : IntegralClosedSubstack (Q.toStackOver X))
    (hw : w.W = Z.W.inverseImage (Q.inclusionOver X).left)
    {A : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack A) Q.toStack) (a : A)
    (h : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X A (p.vcomp (Q.inclusionOver X).left) a)) :
    IsSubstackGenericPointImage (Q.toStackOver X).X w.W
      (dmFiniteTypeProperStacks.pointOfScheme (Q.toStackOver X).X A p a) := by
  obtain ⟨T, t, x, hgen, heq⟩ := h
  obtain ⟨w', σ, -, φ, hw', hσ, -, hσφ, hφ, -, -⟩ :=
    exists_integralClosedSubstack_of_inverseImage_of_le hX Q Z hZ
  obtain rfl : w' = w := integralClosedSubstack_eq_of_W_eq (hw'.trans hw.symm)
  let σ' : StackInGroupoids.Hom Z.W.toStack w'.W.toStack := σ.left
  refine ⟨T, t.vcomp σ', x, ?_, ?_⟩
  · letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points w'.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology w'.W.toStack
    let f : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points w'.W.toStack := stackPointsMap σ'
    have hcont : Continuous f := by
      obtain ⟨g, hg, hgm⟩ := exists_continuous_points_map_mk σ'
      have hfg : f = g := by
        funext q
        induction q using Quot.ind with
        | mk b => exact (stackPointsMap_mk σ' _ _ _).trans (hgm b).symm
      rw [hfg]
      exact hg
    have hsurj : Function.Surjective f := by
      intro q
      induction q using Quot.ind with
      | mk b =>
        haveI := (StackInGroupoids.Hom.isFiberwiseEquiv_iff σ').mp hσ b.S
        refine ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, (σ'.app ⟨op b.S⟩).toFunctor.objPreimage b.x⟩,
          (stackPointsMap_mk σ' _ _ _).trans ?_⟩
        refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (w'.W.toStack.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso
          ((σ'.app ⟨op b.S⟩).toFunctor.objObjPreimageIso b.x)
    have h1 := hgen.image hcont
    rw [Set.image_univ, hsurj.range_eq, closure_univ] at h1
    have h2 : f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) =
        dmFiniteTypeProperStacks.pointOfScheme w'.W.toStack T (t.vcomp σ') x :=
      stackPointsMap_pointOfScheme t σ' x
    rwa [h2] at h1
  · have hinj : Function.Injective (stackPointsMap (Q.inclusionOver X).left) :=
      stackPointsMap_injective_of_fullyFaithful (Q.inclusionOver X).left (fun S => by
        obtain ⟨h1, h2⟩ := isClosedImmersion_fibrewise_fullyFaithful (Q.inclusionOver X).left
          Q.isClosedImmersion S
        exact Functor.FullyFaithful.ofFullyFaithful _)
    refine hinj ((stackPointsMap_pointOfScheme
      ((t.vcomp σ').vcomp (w'.W.inclusionOver (Q.toStackOver X)).left)
      (Q.inclusionOver X).left x).trans (Eq.trans ?_
        (stackPointsMap_pointOfScheme p (Q.inclusionOver X).left a).symm))
    refine Eq.trans (congrArg (fun m => dmFiniteTypeProperStacks.pointOfScheme X.X T m x) ?_) heq
    exact (congrArg (fun m : StackInGroupoids.Hom (schemeStack T) Q.toStack =>
        m.vcomp (Q.inclusionOver X).left)
      ((Category.assoc (obj := StackInGroupoids.{u}) t σ' (w'.W.inclusionOver _).left).trans
        (congrArg (fun m => CategoryStruct.comp (obj := StackInGroupoids.{u}) t m) hσφ))).trans
      ((Category.assoc (obj := StackInGroupoids.{u}) t φ (Q.inclusionOver X).left).trans
        (congrArg (fun m => CategoryStruct.comp (obj := StackInGroupoids.{u}) t m) hφ))

/-- The fundamental class of a closed substack `Q` of `X` is the pushforward along the inclusion of
the fundamental class of `Q` as a stack of its own. -/
theorem closedSubstackFundamentalChowClass_eq_push_top {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (Q : ClosedSubstack X.X) (hQ : IsSeparatedDMFiniteType (Q.toStackOver X))
    (hp : IsProperMorphismDMStacks hQ hX (Q.inclusionOver X)) (d : ℤ) :
    closedSubstackFundamentalChowClass X hX Q d =
      chowProperPushforward K d hQ hX (Q.inclusionOver X) hp
        (closedSubstackFundamentalChowClass (Q.toStackOver X) hQ
          (top_isClosedSubstack (Q.toStackOver X).X).choose d) := by
  classical
  let Y := Q.toStackOver X
  let Top : ClosedSubstack Y.X := (top_isClosedSubstack Y.X).choose
  have hTop : ∀ T x, Top.objects.prop T x := fun T x => by
    rw [(top_isClosedSubstack Y.X).choose_spec]; trivial
  have hleTop : ∀ A : ClosedSubstack Y.X, A ≤ Top := fun A =>
    ClosedSubstack.le_iff.mpr fun T x _ => hTop T x
  choose V hVdim hVQ hwV hVpush using
    exists_integralClosedSubstack_of_closedSubstack hX Q hQ hp
  let β := (closedSubstackFundamentalCycle_existsUnique Y hQ Top d).exists.choose
  have hβ : IsClosedSubstackFundamentalCycle Y hQ Top d β :=
    (closedSubstackFundamentalCycle_existsUnique Y hQ Top d).exists.choose_spec
  let φ : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d} →
      {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d} :=
    fun w => ⟨V w.1, (hVdim w.1).trans w.2.1, w.2.2⟩
  have hφ : Function.Injective φ := by
    intro w w' h
    have h1 : V w.1 = V w'.1 := congrArg Subtype.val h
    refine Subtype.ext (integralClosedSubstack_eq_of_W_eq ?_)
    rw [hwV w.1, hwV w'.1, h1]
  have hα : IsClosedSubstackFundamentalCycle X hX Q d (Finsupp.mapDomain φ β) := by
    intro Z
    dsimp only
    by_cases hZ : Z.1.W ≤ Q
    · obtain ⟨w, -, -, -, hw, -, -, -, -, -, hwdim⟩ :=
        exists_integralClosedSubstack_of_inverseImage_of_le hX Q Z.1 hZ
      let w₀ : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d} :=
        ⟨w, hwdim.trans Z.2.1, Z.2.2⟩
      have hφw : φ w₀ = Z := by
        refine Subtype.ext (integralClosedSubstack_eq_of_W_eq ?_)
        have h := (hwV w).symm.trans hw
        exact le_antisymm (ClosedSubstack.le_of_inverseImage_inclusion_le (hVQ w) h.le)
          (ClosedSubstack.le_of_inverseImage_inclusion_le hZ h.ge)
      have hval : Finsupp.mapDomain φ β Z = β w₀ := by
        rw [← hφw]; exact Finsupp.mapDomain_apply_of_injective hφ β w₀
      have hmax : (∀ Y' : IntegralClosedSubstack X, Y'.W ≤ Q → Z.1.W ≤ Y'.W → Y'.W ≤ Z.1.W) ↔
          ∀ Y' : IntegralClosedSubstack Y, Y'.W ≤ Top → w.W ≤ Y'.W → Y'.W ≤ w.W := by
        constructor
        · intro h Y' _ hwY
          rw [hw, hwV Y'] at hwY ⊢
          exact ClosedSubstack.inverseImage_le_inverseImage _
            (h (V Y') (hVQ Y') (ClosedSubstack.le_of_inverseImage_inclusion_le hZ hwY))
        · intro h Y' hY' hZY
          obtain ⟨y, -, -, -, hy, -⟩ :=
            exists_integralClosedSubstack_of_inverseImage_of_le hX Q Y' hY'
          refine ClosedSubstack.le_of_inverseImage_inclusion_le hY' ?_
          have := h y (hleTop _) (by
            rw [hw, hy]; exact ClosedSubstack.inverseImage_le_inverseImage _ hZY)
          rwa [hw, hy] at this
      refine ⟨fun hm => ⟨closedSubstack_witnessAtlas_exists hX Q Z.1 hm.1 hm.2, ?_⟩, fun hm => ?_⟩
      · intro A hA p a hpe hps ha
        rw [hval]
        let p' : StackInGroupoids.Hom (schemeStack A) Top.toStack := Top.lift p fun T x => hTop T _
        have hp' : p'.vcomp (Top.inclusionOver Y).left = p := Top.lift_comp_inclusion p _
        have hincl : (Top.inclusionOver Y).left.IsFiberwiseEquiv := by
          rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
          intro T
          change ((Top.objects.prop ⟨op T⟩).ι).IsEquivalence
          exact { essSurj := ⟨fun y => ⟨⟨y, hTop _ y⟩, ⟨Iso.refl _⟩⟩⟩ }
        refine ((hβ w₀).1 ⟨hleTop _, hmax.mp hm.2⟩).2 A hA p' a
          (isRepresentableWith_of_postcomp_fiberwiseEquiv p' _ hincl (by rw [hp']; exact hpe))
          (isRepresentableWith_of_postcomp_fiberwiseEquiv p' _ hincl (by rw [hp']; exact hps))
          ⟨ha.1, ?_⟩
        have h := isSubstackGenericPointImage_inverseImage hX Q Z.1 hZ w hw p a ha.2
        rw [← hp'] at h
        exact h
      · rw [hval]
        exact (hβ w₀).2 fun h => hm ⟨hZ, hmax.mpr h.2⟩
    · refine ⟨fun hm => absurd hm.1 hZ, fun _ => ?_⟩
      refine Finsupp.mapDomain_of_notMem_range β Z ?_
      rintro ⟨w, rfl⟩
      exact hZ (hVQ w.1)
  have hcycle : (closedSubstackFundamentalCycle_existsUnique X hX Q d).exists.choose =
      Finsupp.mapDomain φ β :=
    (closedSubstackFundamentalCycle_existsUnique X hX Q d).unique
      (closedSubstackFundamentalCycle_existsUnique X hX Q d).exists.choose_spec hα
  let L : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d →ₗ[ℚ] rationalChowGroup X.X d :=
    (rationalChowQuotientComparison X hX d).exists.choose.toLinearMap.comp
      (rationalEquivalenceSubspace K X hX d).mkQ
  rw [chowProperPushforward_closedSubstackFundamentalChowClass]
  change L (closedSubstackFundamentalCycle_existsUnique X hX Q d).exists.choose =
    β.sum fun Z q => q • chowProperPushforward K d hQ hX (Q.inclusionOver X) hp
      (closedSubstackFundamentalChowClass Y hQ Z.1.W d)
  rw [hcycle, Finsupp.mapDomain, map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [hVpush w.1 d w.2, closedSubstackFundamentalChowClass_eq_quotient_single hX (V w.1) d
    (φ w).2, ← Finsupp.smul_single_one (φ w) (β w), map_smul]
  rfl

end HodgeAtoms.Stack
