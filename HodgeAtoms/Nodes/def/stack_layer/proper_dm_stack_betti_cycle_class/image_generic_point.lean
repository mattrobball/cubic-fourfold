module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_closure
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical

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

/-- If the fundamental cycles of two `d`-dimensional projective varieties push forward to nonzero
multiples of the same substack cycle, their generic points have the same image in the stack. -/
theorem image_point_eq_of_pushforward (hG : IsSeparatedDMFiniteType G)
    (U U' : Over S) [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left]
    [IsProjective U.hom] [AlgebraicGeometry.IsIntegral U'.left] [IsLocallyNoetherian U'.left]
    [IsProjective U'.hom] (h : StackOver.Hom Rep(U) G) (h' : StackOver.Hom Rep(U') G)
    (hp : IsProperMorphismDMStacks (schemeStackOver_dm_ft U) hG h)
    (hp' : IsProperMorphismDMStacks (schemeStackOver_dm_ft U') hG h')
    (d : ℕ) (V : {W : IntegralSubstack.IntegralClosedSubstack G //
      W.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)})
    (c c' : ℚ) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
      (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ))
    (hβ : PointCycle(U, d, genericPoint U.left, β))
    (hpush : cyclePushforward (schemeStackOver_dm_ft U) hG h hp (d : ℤ) β =
      c • Finsupp.single V 1)
    (β' : rationalCycleGroupDMStack Rep(U') (schemeStackOver_dm_ft U').1
      (schemeStackOver_dm_ft U').2.1 (schemeStackOver_dm_ft U').2.2 (d : ℤ))
    (hβ' : PointCycle(U', d, genericPoint U'.left, β'))
    (hpush' : cyclePushforward (schemeStackOver_dm_ft U') hG h' hp' (d : ℤ) β' =
      c' • Finsupp.single V 1) :
    StackPoints.ofScheme h.left (genericPoint U.left) =
      StackPoints.ofScheme h'.left (genericPoint U'.left) := by
  have key : ∀ (W : Over S) [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left]
      [IsProjective W.hom] (k : StackOver.Hom Rep(W) G)
      (hk : IsProperMorphismDMStacks (schemeStackOver_dm_ft W) hG k)
      (b : ℚ) (_ : b ≠ 0)
      (γ : rationalCycleGroupDMStack Rep(W) (schemeStackOver_dm_ft W).1
        (schemeStackOver_dm_ft W).2.1 (schemeStackOver_dm_ft W).2.2 (d : ℤ))
      (_ : PointCycle(W, d, genericPoint W.left, γ))
      (_ : cyclePushforward (schemeStackOver_dm_ft W) hG k hk (d : ℤ) γ =
        b • Finsupp.single V 1),
      closure ({StackPoints.ofScheme k.left (genericPoint W.left)} : Set (StackPoints G.X)) =
        (Set.range V.1.W.pointsMap : Set (StackPoints G.X)) := by
    intro W _ _ _ k hk b hb γ hγ hpushγ
    obtain ⟨V', hcl, hV'⟩ := exists_image_substack_of_pointCycle hG W k hk d γ hγ
    rw [Finsupp.smul_single_one] at hpushγ
    rcases hV' with ⟨hdim, b', hb'⟩ | h0
    · rw [hpushγ] at hb'
      rcases (Finsupp.single_eq_single_iff _ _ _ _).mp hb' with ⟨hVV, -⟩ | ⟨h1, -⟩
      · rw [hcl, hVV]
      · exact absurd h1 hb
    · rw [hpushγ, Finsupp.single_eq_zero] at h0
      exact absurd h0 hb
  have h1 := key U h hp c hc β hβ hpush
  have h2 := key U' h' hp' c' hc' β' hβ' hpush'
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let : TopologicalSpace (dmFiniteTypeProperStacks.points G.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have : T0Space (dmFiniteTypeProperStacks.points V.1.W.toStack) :=
    integralClosedSubstack_points_t0Space hG V.1
  set x : dmFiniteTypeProperStacks.points G.X :=
    StackPoints.ofScheme h.left (genericPoint U.left) with hx
  set y : dmFiniteTypeProperStacks.points G.X :=
    StackPoints.ofScheme h'.left (genericPoint U'.left) with hy
  change closure {x} = Set.range V.1.W.pointsMap at h1
  change closure {y} = Set.range V.1.W.pointsMap at h2
  change x = y
  obtain ⟨a, ha⟩ : x ∈ Set.range V.1.W.pointsMap := h1 ▸ subset_closure rfl
  obtain ⟨b, hb⟩ : y ∈ Set.range V.1.W.pointsMap := h2 ▸ subset_closure rfl
  have hins : Inseparable x y := inseparable_iff_closure_eq.mpr (h1.trans h2.symm)
  rw [← ha, ← hb] at hins ⊢
  exact congrArg _ (V.1.W.pointsMap_embedding.isInducing.inseparable_iff.mp hins).eq

end HodgeAtoms.Stack
