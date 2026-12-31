module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover

import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_node_open
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_mono
import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_full
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.cartesian_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_cartesian
import HodgeAtoms.Nodes.«def».qrr_flow.grr.actual_chart.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

set_option quotPrecheck false in
local notation "h(" U ")" => schemeOverStack U

/-- The scheme pullback of the ambient universal curve represents the universal curve over the restricted chart and its map to the ambient family agrees with composition of stable maps. -/
theorem qrrCoverCurve {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left]
    {n : ℕ} {β : H₂(F)} {d : H₂(A)} (s : β ≠ 0 ∨ 3 ≤ n) (t : d ≠ 0 ∨ 3 ≤ n)
    {g : StackOver.Hom M(F,n,β) M(A,n,d)} {p : StackOver.Hom M(F,n+1,β) M(A,n+1,d)}
    (hg : QrrFlowGRRPostcomp j g) (hp : QrrFlowGRRPostcomp j p)
    {X P R : Over B₀} (i : X ⟶ P) (v : R ⟶ P)
    (a : StackOver.Hom h(X) M(F,n,β)) (q : StackOver.Hom h(P) M(A,n,d))
    (u : StackOver.Hom h(R) M(A,n+1,d))
    (sa : IsTwoCartesian a.left (schemeStackMap i.left) g.left q.left)
    (su : IsTwoCartesian u.left (schemeStackMap v.left) fg(A,n,d,t).left q.left) :
    ∃ (C : Over B₀) (π : C ⟶ X) (k : C ⟶ R) (w : StackOver.Hom h(C) M(F,n+1,β)),
      IsPullback k.left π.left v.left i.left ∧
      IsTwoCartesian w.left (schemeStackMap π.left) fg(F,n,β,s).left a.left ∧
      Nonempty (@Iso (h(C).X.toSchPseudofunctor ⟶ M(A,n+1,d).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (w.left.vcomp p.left)
          ((schemeStackMap k.left).vcomp u.left)) := by
  let K := pullback v.left i.left
  let r : K ⟶ R.left := pullback.fst _ _
  let l : K ⟶ X.left := pullback.snd _ _
  have pb : IsPullback r l v.left i.left := IsPullback.of_hasPullback _ _
  let C : Over B₀ := Over.mk (l ≫ X.hom)
  let π : C ⟶ X := Over.homMk l rfl
  let k : C ⟶ R := Over.homMk r (by
    change r ≫ R.hom = l ≫ X.hom
    exact (by rw [← Over.w v, ← Category.assoc, pb.w, Category.assoc, Over.w i]))
  have big := isTwoCartesian_paste_left su (schemePullbackIsTwoCartesian pb) rfl rfl
  obtain ⟨cell⟩ := nonempty_iso_of_isTwoCartesian sa
  obtain ⟨w, hw, hw'⟩ := exists_isTwoCartesian_of_paste (qrrPostcompCartesian s t hg hp) cell big
  have hw₀ : IsTwoCartesian w (schemeOverStackMap π).left fg(F,n,β,s).left a.left := by
    rw [schemeOverStackMap_left]
    exact hw
  obtain ⟨z, hz⟩ := exists_over_hom fg(F,n,β,s) (schemeOverStackMap π) a w
    (nonempty_iso_of_isTwoCartesian hw₀)
  refine ⟨C, π, k, z, pb, ?_, ?_⟩
  · rw [hz]
    exact hw
  · rw [hz]
    exact hw'

/-- A scheme chart of the universal curve gives a proper flat projection of pure relative dimension one. -/
theorem qrrCoverProjection {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    (s : β ≠ 0 ∨ 3 ≤ n) {X C : Over B₀} (hX : IsSeparatedDMFiniteType h(X)) (π : C ⟶ X)
    (a : StackOver.Hom h(X) M(F,n,β)) (w : StackOver.Hom h(C) M(F,n+1,β))
    (hw : IsTwoCartesian w.left (schemeStackMap π.left) fg(F,n,β,s).left a.left) :
    ∃ (hC : IsSeparatedDMFiniteType h(C)) (f : StackOver.Hom h(C) h(X)),
      f.left = schemeStackMap π.left ∧ IsFlatMorphismDMStacks f.left ∧
      IsPureRelativeDimensionDMStacks f.left 1 ∧ IsProperMorphismDMStacks hC hX f := by
  let f := schemeOverStackMap π
  have hf : f.left = schemeStackMap π.left := schemeOverStackMap_left π
  have sq : IsTwoCartesian w.left f.left fg(F,n,β,s).left a.left := by rw [hf]; exact hw
  have hC := isSeparatedDM_of_cartesian hM(F,n+1,β) hX hM(F,n,β)
    (a := w) (l := f) (r := fg(F,n,β,s)) (b := a) sq
  obtain ⟨flat, pure, _⟩ := qrrActualChart F n β s
  obtain ⟨ff, df⟩ := isFlat_and_pure_of_isTwoCartesian_left sq flat pure
  have pr := properDMStack_hom_isProper hM(F,n+1,β) hM(F,n,β)
    (stableMapDMRealization_properties.{0} F (n+1) β).2.2.2.2.2 fg(F,n,β,s)
  exact ⟨hC, f, hf, ff, df, isProperMorphismDMStacks_of_isTwoCartesian
    hM(F,n+1,β) hM(F,n,β) hC hX pr (g := a) (g' := w) (p' := f) sq⟩

end HodgeAtoms
