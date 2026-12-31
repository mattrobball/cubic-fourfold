module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_field_iso.isGenericPoint_map_of_denseRange

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)
set_option quotPrecheck false in
local notation3 "PointCycle(" U ", " d ", " x ", " β ")" =>
  (∃ hx : x ∈ Chow.pointsOfDimension (Over.left U) ((d : ℕ) : ℤ),
    LinearMap.lTensor ℚ (exists_addEquiv_cyclesOfDimension_schemeStack (Over.left U)
          ((d : ℕ) : ℤ)).choose.toAddMonoidHom.toIntLinearMap
        ((rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) ((d : ℕ) : ℤ)).choose β) =
      (1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)

variable {G : StackOver S}

/-- The fundamental cycle of a projective variety is the class of one integral closed substack,
whose points are the closure of the generic point. -/
private theorem exists_substack_single_of_pointCycle (U : Over S)
    [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left] [IsProjective U.hom]
    (d : ℕ) (β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
      (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ))
    (hβ : PointCycle(U, d, genericPoint U.left, β)) :
    ∃ w : {W : IntegralClosedSubstack (Rep(U)) //
        W.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)},
      β = Finsupp.single w 1 ∧
      closure ({(StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack U.left).toSchPseudofunctor)
          (genericPoint U.left))} : Set (StackPoints (schemeStack U.left))) =
        (Set.range w.1.W.pointsMap : Set (StackPoints (schemeStack U.left))) := by
  obtain ⟨hx, hβe⟩ := hβ
  have hX := schemeStackOver_dm_ft U
  have hspec := (rationalCycleBasisComparison (Rep(U)) (schemeStackOver_dm_ft U) (d : ℤ)).choose_spec
  set e := (rationalCycleBasisComparison (Rep(U)) (schemeStackOver_dm_ft U) (d : ℤ)).choose with he
  have hAspec := (exists_addEquiv_cyclesOfDimension_schemeStack U.left (d : ℤ)).choose_spec
  set A := (exists_addEquiv_cyclesOfDimension_schemeStack U.left (d : ℤ)).choose with hA
  have hφ := isHomeomorph_stackPointsOfScheme_id U.left
  set φ := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack U.left).toSchPseudofunctor) with hφdef
  set p := φ (genericPoint U.left) with hp
  let α₀ := A.symm ⟨Function.locallyFinsuppWithin.single (genericPoint U.left) (1 : ℤ),
    HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩
  have hα₀ : e β = (1 : ℚ) ⊗ₜ[ℤ] α₀ := by
    apply (LinearEquiv.lTensor ℚ A.toIntLinearEquiv).injective
    change LinearMap.lTensor ℚ A.toAddMonoidHom.toIntLinearMap (e β) =
      (1 : ℚ) ⊗ₜ[ℤ] A α₀
    rw [hβe, AddEquiv.apply_symm_apply]
  have hα₀val : ∀ q : StackPoints (schemeStack U.left),
      (α₀ : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack U.left))) ℤ) q =
        if q = p then 1 else 0 := by
    intro q
    obtain ⟨y, rfl⟩ := hφ.bijective.surjective q
    rw [← hAspec α₀ y, AddEquiv.apply_symm_apply, Function.locallyFinsuppWithin.single_apply]
    exact if_congr hφ.bijective.injective.eq_iff.symm rfl rfl
  let f : cyclesOfDimension (schemeStack U.left) (d : ℤ) →+ ℤ :=
    { toFun := fun α => (α : Function.locallyFinsuppWithin
        (Set.univ : Set (StackPoints (schemeStack U.left))) ℤ) p
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let F := (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap ∘ₗ
    LinearMap.baseChange ℚ f.toIntLinearMap
  have hF : ∀ α : cyclesOfDimension (schemeStack U.left) (d : ℤ),
      F ((1 : ℚ) ⊗ₜ[ℤ] α) = ((α : Function.locallyFinsuppWithin
        (Set.univ : Set (StackPoints (schemeStack U.left))) ℤ) p : ℚ) := by
    intro α
    change (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)
      (LinearMap.baseChange ℚ f.toIntLinearMap ((1 : ℚ) ⊗ₜ[ℤ] α)) = _
    rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, zsmul_one]
    rfl
  have hFβ : F (e β) = 1 := by
    rw [hα₀, hF, hα₀val, ite_eq_left rfl, Int.cast_one]
  have hsum : β = ∑ w ∈ β.support, β w • Finsupp.single w 1 := by
    conv_lhs => rw [← Finsupp.sum_single β]
    exact Finset.sum_congr rfl fun w _ => (Finsupp.smul_single_one w (β w)).symm
  have hne : ∃ w, F (e (Finsupp.single w 1)) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : F (e β) = 0 := by
      rw [hsum, map_sum, map_sum]
      exact Finset.sum_eq_zero fun w _ => by rw [map_smul, map_smul, h w, smul_zero]
    rw [hFβ] at h0
    exact one_ne_zero h0
  obtain ⟨w, hw⟩ := hne
  obtain ⟨U', t, ht, hts⟩ := w.1.etaleAtlas_exists
  obtain ⟨ξ, α, hcl, -, hαξ, hew⟩ := hspec w U' t ht hts
  have hpξ : p = ξ := by
    by_contra hne
    apply hw
    rw [hew, hF, hαξ, Function.locallyFinsuppWithin.single_apply, ite_eq_right hne, Int.cast_zero]
  have hαα₀ : α = α₀ := by
    refine Subtype.ext (Function.locallyFinsuppWithin.ext fun q => ?_)
    rw [hα₀val q, hαξ, Function.locallyFinsuppWithin.single_apply, hpξ]
  refine ⟨w, e.injective (by rw [hα₀, hew, hαα₀]), ?_⟩
  rw [hpξ]
  refine hcl.trans ?_
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    refine ⟨ht.1, ht.2.1, fun T s => ?_⟩
    obtain ⟨R, π, hπ⟩ := ht.2.2 T s
    exact ⟨R, π, by have := hπ; infer_instance⟩
  have hsurj : Function.Surjective (StackPoints.ofScheme t) :=
    smoothAtlas_pointOfScheme_surjective w.1.W.toStack ⟨U', t, hsmooth, hts⟩
  have hcomp : ∀ y : U', StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver (Rep(U)) w.1.W).left) y =
        w.1.W.pointsMap (StackPoints.ofScheme t y) := fun y => rfl
  ext q
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (hcomp y).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := hsurj z
    exact ⟨y, hcomp y⟩

/-- The image of the generic point of a projective variety under a proper morphism to a DM stack
is the generic point of the integral closed substack that carries the pushforward of the
fundamental cycle. -/
theorem exists_image_substack_of_pointCycle (hG : IsSeparatedDMFiniteType G)
    (U : Over S) [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left]
    [IsProjective U.hom] (h : StackOver.Hom Rep(U) G)
    (hp : IsProperMorphismDMStacks (schemeStackOver_dm_ft U) hG h)
    (d : ℕ) (β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
      (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ))
    (hβ : PointCycle(U, d, genericPoint U.left, β)) :
    ∃ V : IntegralClosedSubstack G,
      closure ({StackPoints.ofScheme h.left (genericPoint U.left)} : Set (StackPoints G.X)) =
        (Set.range V.W.pointsMap : Set (StackPoints G.X)) ∧
      ((∃ (hV : V.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)) (c : ℚ),
          cyclePushforward (schemeStackOver_dm_ft U) hG h hp (d : ℤ) β =
            Finsupp.single ⟨V, hV⟩ c) ∨
        cyclePushforward (schemeStackOver_dm_ft U) hG h hp (d : ℤ) β = 0) := by
  obtain ⟨w, hβw, hcl⟩ := exists_substack_single_of_pointCycle U d β hβ
  obtain ⟨V, r, dN, -, ⟨α⟩, hdense, -, hEq, hZero⟩ :=
    cyclePushforward_single_spec (schemeStackOver_dm_ft U) hG h hp (d : ℤ) w
  refine ⟨V, ?_, ?_⟩
  swap
  · by_cases hV : V.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)
    · exact Or.inl ⟨hV, _, by rw [hβw]; exact hEq hV⟩
    · exact Or.inr (by rw [hβw]; exact hZero hV)
  let : ∀ X : StackInGroupoids.{0}, TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
    fun X => dmFiniteTypeProperStacks.pointsTopology X
  have hι : Topology.IsClosedEmbedding w.1.W.pointsMap :=
    ⟨w.1.W.pointsMap_embedding, w.1.W.pointsMap_isClosed_range⟩
  have hκ : Topology.IsClosedEmbedding V.W.pointsMap :=
    ⟨V.W.pointsMap_embedding, V.W.pointsMap_isClosed_range⟩
  let p : dmFiniteTypeProperStacks.points (schemeStack U.left) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U.left).toSchPseudofunctor)
      (genericPoint U.left)
  change closure {p} = Set.range w.1.W.pointsMap at hcl
  obtain ⟨η, hη⟩ : p ∈ Set.range w.1.W.pointsMap := hcl ▸ subset_closure rfl
  have hηgen : IsGenericPoint η Set.univ := by
    have h1 := hι.closure_image_eq {η}
    rw [Set.image_singleton, hη, hcl, ← Set.image_univ] at h1
    change closure {η} = Set.univ
    exact (Set.image_injective.mpr hι.injective h1).symm
  obtain ⟨g, hgc, hg⟩ := stackPoints_map_continuous r.left
  have hgd : DenseRange g := by
    refine Dense.mono ?_ hdense
    rintro y ⟨a, rfl⟩
    exact ⟨_, hg a⟩
  have hggen := isGenericPoint_map_of_denseRange hgc hgd hηgen
  have hgmap : ∀ z, g z = stackPointsMap r.left z := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      exact (hg ⟨a.S, a.isSpecOfField, a.x⟩).trans
        (stackPointsMap_mk r.left a.S a.isSpecOfField a.x).symm
  have hιmap : ∀ z, w.1.W.pointsMap z =
      stackPointsMap (w.1.W.inclusionOver (Rep(U))).left z := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      exact (stackPointsMap_mk (w.1.W.inclusionOver (Rep(U))).left a.S a.isSpecOfField a.x).symm
  have hκmap : ∀ z, V.W.pointsMap z = stackPointsMap (V.W.inclusionOver G).left z := by
    intro z
    induction z using Quot.ind with
    | _ a => exact (stackPointsMap_mk (V.W.inclusionOver G).left a.S a.isSpecOfField a.x).symm
  have E1 := stackPointsMap_comp_of_iso (w.1.W.inclusionOver (Rep(U))).left h.left
    ((w.1.W.inclusionOver (Rep(U))).left.vcomp h.left) (Iso.refl _)
  have E2 := stackPointsMap_comp_of_iso r.left (V.W.inclusionOver G).left
    ((w.1.W.inclusionOver (Rep(U))).left.vcomp h.left) α
  have himg : StackPoints.ofScheme h.left (genericPoint U.left) = V.W.pointsMap (g η) := by
    have h1 : stackPointsMap h.left p =
        StackPoints.ofScheme h.left (genericPoint U.left) := by
      refine (stackPointsMap_ofScheme_comp _ h.left _).trans ?_
      rfl
    rw [← h1, ← hη, hιmap]
    refine Eq.trans ?_ (hκmap (g η)).symm
    have h2 : stackPointsMap (V.W.inclusionOver G).left (g η) =
        stackPointsMap (V.W.inclusionOver G).left (stackPointsMap r.left η) :=
      congrArg _ (hgmap η)
    exact ((congrFun E1 η).trans (congrFun E2 η).symm).trans h2.symm
  rw [himg]
  change closure {V.W.pointsMap (g η)} = Set.range V.W.pointsMap
  have h3 := (hggen.image hκ.continuous).def
  exact h3.trans ((congrArg closure Set.image_univ).trans hκ.isClosed_range.closure_eq)

end HodgeAtoms.Stack
