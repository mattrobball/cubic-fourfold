module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.top_chern_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_flat
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api.chow_proper_pushforward_def
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_d_flat_pullback

/-!
# Zero-section self-intersection formula on a Deligne–Mumford stack (Fulton Corollary 6.3)

On a separated finite-type Deligne–Mumford stack `X` over a field `K`, for a finite locally free
module `E` of constant rank `r` with total space `V → X` and zero section `s₀ : X → V`:
on the projective completion `P = P_X(E ⊕ 𝒪_X)`, the top Chern class `c_r(q^*E ⊗ 𝒪(1)) ∩ q^* α`
restricts to `0` on `P \ 0_P(X)` (by `chernVanishing` applied to the tautological section),
hence equals `(0_P)_* β` by `chowLocalizationSequence`. Pushing forward along `q : P → X`
gives `β = α` by `topChernProjection`. Pulling back along the open chart `j : V ↪ P` gives
`π^* (c_r(E) ∩ α) = (s₀)_* α`, and applying `rationalChowZeroSectionGysin = (π^*)⁻¹` yields
`0^!_E ((s₀)_* α) = c_r(E) ∩ α`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Fulton Corollary 6.3 on a separated finite-type DM stack: given the closed zero-section
substack `Z₀ ⊂ P = P_X(E ⊕ 𝒪_X)` on whose complement `P \ Z₀` the bundle `F = q^*E ⊗ 𝒪(1)`
carries a nowhere-vanishing section, `0^!_E ((s₀)_* α) = c_r(E) ∩ α`. -/
theorem zeroSection_selfIntersection_eq_topChern_of_tautologicalSection
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford (bundleTotalSpace hX.1 bundle).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (bundleTotalSpace hX.1 bundle) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (bundleTotalSpace hX.1 bundle))
    (hπFlat : IsFlatMorphismDMStacks (bundleProj hX.1 bundle).left)
    (hπDim : IsPureRelativeDimensionDMStacks (bundleProj hX.1 bundle).left r)
    (s₀ : StackOver.Hom X (bundleTotalSpace hX.1 bundle))
    (hs₀Proper : IsProperMorphismDMStacks hX hV s₀)
    (Z₀ : ClosedSubstack (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1.X)
    (hZ₀_compl_sec :
      let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
      let q := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
      let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
        ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
          HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
          stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
      let taut := projectiveCompletionTaut X hX.1 E bundle.rank_eq
      let F := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
      let U := (Z₀.openComplement P).1
      let jU := (Z₀.openComplement P).2
      let FU : StackFiniteLocallyFreeModule U.X := stackFiniteLocallyFree_pullback jU.left F
      let eFU : SheafOfModules.{u + 1} (structureSheaf U.X.toSchPseudofunctor) :=
        stackFiniteLocallyFree_toEtale FU
      ∀ (hU : IsDeligneMumford U.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack U ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack U),
        ∃ (ξ : eFU.sections) (hlf : eFU.IsLocallyFree),
          IsNowhereVanishing ⟨U, hU⟩ ⟨eFU, hlf⟩ ξ)
    (hZ₀_eq_zero :
      let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
      let q := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
      let V := bundleTotalSpace hX.1 bundle
      let j : StackOver.Hom V P :=
        CategoryStruct.comp
          (X := StackOver.toOver V)
          (Y := StackOver.toOver (projectiveCompletionAffineChart X hX.1 E bundle.rank_eq))
          (Z := StackOver.toOver P)
          (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle)
          (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq)
      let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
        ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
          HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
          stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
      let hqProper : IsProperMorphismDMStacks hP hX q := stackProjectiveBundle_isProper hX _ _
      ∀ (hZ : IsDeligneMumford (Z₀.toStackOver P).X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver P) ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver P))
        (hi : IsProperMorphismDMStacks hZ hP (Z₀.inclusionOver P))
        (hj : IsFlatMorphismDMStacks j.left) (hj0 : IsPureRelativeDimensionDMStacks j.left 0)
        (d : ℤ) (γ : rationalChowGroup (Z₀.toStackOver P).X d),
        rationalChowFlatPullback hV hP j hj 0 hj0 d
          (chowProperPushforward K d hZ hP (Z₀.inclusionOver P) hi γ) =
        rationalChowReindex (Int.add_zero d).symm
          (chowProperPushforward K d hX hV s₀ hs₀Proper
            (chowProperPushforward K d hP hX q hqProper
              (chowProperPushforward K d hZ hP (Z₀.inclusionOver P) hi γ))))
    (hTwistingTrivOnV :
      let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
      let q := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
      let V := bundleTotalSpace hX.1 bundle
      let j : StackOver.Hom V P :=
        CategoryStruct.comp
          (X := StackOver.toOver V)
          (Y := StackOver.toOver (projectiveCompletionAffineChart X hX.1 E bundle.rank_eq))
          (Z := StackOver.toOver P)
          (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle)
          (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq)
      let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
        ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
          HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
          stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
      let taut := projectiveCompletionTaut X hX.1 E bundle.rank_eq
      let F := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
      have hF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r := by
        intro x t
        change ((stackFiniteLocallyFree_pullback q.left E).pullback x ⊗ taut.twisting.pullback x).rank t = r
        have h1 : ((stackFiniteLocallyFree_pullback q.left E).pullback x).rank t = r :=
          bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t
        rw [FiniteLocallyFreeSheaf.rank_tensor_apply, h1, taut.twisting_rank_eq x t,
          mul_one]
      let hqFlat : IsFlatMorphismDMStacks q.left := stackProjectiveBundle_isFlat hX.1 _ _
      let hqRel : IsPureRelativeDimensionDMStacks q.left r :=
        stackProjectiveBundle_isPureRelativeDimension hX.1 _ (by omega) _
      ∀ (hj : IsFlatMorphismDMStacks j.left) (hj0 : IsPureRelativeDimensionDMStacks j.left 0)
        (d : ℤ) (α : rationalChowGroup X.X d),
        rationalChowFlatPullback hV hP j hj 0 hj0 d
          (cast (congrArg (rationalChowGroup P.X) (add_sub_cancel_right d (r : ℤ)))
            (chernOperationsDMStacks P hP F r hF r (d + (r : ℤ))
              (rationalChowFlatPullback hP hX q hqFlat r hqRel d α))) =
        rationalChowReindex (by omega)
          (rationalChowFlatPullback hV hX (bundleProj hX.1 bundle) hπFlat r hπDim (d - (r : ℤ))
            (chernOperationsDMStacks X hX E r bundle.rank_eq r d α)))
    (d : ℤ) (α : rationalChowGroup X.X d) :
    rationalChowZeroSectionGysin X hX r E bundle hV hπFlat hπDim (d - (r : ℤ))
      (rationalChowReindex (by omega) (chowProperPushforward K d hX hV s₀ hs₀Proper α)) =
    chernOperationsDMStacks X hX E r bundle.rank_eq r d α := by
  let V := bundleTotalSpace hX.1 bundle
  let π := bundleProj hX.1 bundle
  let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
  let q := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
  let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
    ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
      HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
      stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
  let hqProper : IsProperMorphismDMStacks hP hX q := stackProjectiveBundle_isProper hX _ _
  let hqFlat : IsFlatMorphismDMStacks q.left := stackProjectiveBundle_isFlat hX.1 _ _
  let hqRel : IsPureRelativeDimensionDMStacks q.left r :=
    stackProjectiveBundle_isPureRelativeDimension hX.1 _ (by omega) _
  let taut := projectiveCompletionTaut X hX.1 E bundle.rank_eq
  let F := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
  have hF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r := by
    intro x t
    change ((stackFiniteLocallyFree_pullback q.left E).pullback x ⊗ taut.twisting.pullback x).rank t = r
    have h1 : ((stackFiniteLocallyFree_pullback q.left E).pullback x).rank t = r :=
      bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t
    rw [FiniteLocallyFreeSheaf.rank_tensor_apply, h1, taut.twisting_rank_eq x t, mul_one]
  let j : StackOver.Hom V P :=
    CategoryStruct.comp
      (X := StackOver.toOver V)
      (Y := StackOver.toOver (projectiveCompletionAffineChart X hX.1 E bundle.rank_eq))
      (Z := StackOver.toOver P)
      (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle)
      (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq)
  obtain ⟨hj, hj0⟩ := projectiveCompletionChart_flat X hX.1 r E bundle
  -- Step 1: On `P`, `c_r(F) ∩ q^* α` restricts to `0` on `U = P \ Z₀` by `chernVanishing`,
  -- hence lies in the image of `(Z₀ ↪ P)_*` by `chowLocalizationSequence`.
  obtain ⟨hZ, hU, hi, hjU, hjUdim, hopen, allDegrees⟩ := chowLocalizationSequence P Z₀ hP
  obtain ⟨_, _, _, hexact, _⟩ := allDegrees d
  let topClass : rationalChowGroup P.X d :=
    cast (congrArg (rationalChowGroup P.X) (add_sub_cancel_right d (r : ℤ)))
      (chernOperationsDMStacks P hP F r hF r (d + (r : ℤ))
        (rationalChowFlatPullback hP hX q hqFlat r hqRel d α))
  obtain ⟨ξ, hlf, hξ⟩ := hZ₀_compl_sec hU
  have hResZero : rationalChowFlatPullback hU hP (Z₀.openComplement P).2 hjU 0 hjUdim d topClass = 0 := by
    have hFU : ∀ (x : (Z₀.openComplement P).1.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback (Z₀.openComplement P).2.left F).pullback x).rank t = r :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map (Z₀.openComplement P).2.left).obj x) t
    have hVan := chernVanishing (Z₀.openComplement P).1 hU
      (stackFiniteLocallyFree_pullback (Z₀.openComplement P).2.left F) r hFU hlf ξ hξ
      (d + (r : ℤ) + 0)
      (rationalChowFlatPullback hU hP (Z₀.openComplement P).2 hjU 0 hjUdim (d + (r : ℤ))
        (rationalChowFlatPullback hP hX q hqFlat r hqRel d α))
    obtain ⟨_, _, hPB⟩ := (chernOperationsPart3DFlatPullback (K := K) P hP F r hF).1
      (d + (r : ℤ)) r (Z₀.openComplement P).1 hU (Z₀.openComplement P).2 hopen
    have h0 := (hPB (rationalChowFlatPullback hP hX q hqFlat r hqRel d α)).trans hVan
    have hz : ∀ (a b : ℤ) (h : a = b) (z : rationalChowGroup (Z₀.openComplement P).1.X a),
        cast (congrArg (rationalChowGroup (Z₀.openComplement P).1.X) h) z = 0 → z = 0 := by
      intro a b h z hz0
      subst h
      exact hz0
    have htr : ∀ (a b : ℤ) (h : a = b) (y : rationalChowGroup P.X a),
        rationalChowFlatPullback hU hP (Z₀.openComplement P).2 hjU 0 hjUdim a y = 0 →
        rationalChowFlatPullback hU hP (Z₀.openComplement P).2 hjU 0 hjUdim b
          (cast (congrArg (rationalChowGroup P.X) h) y) = 0 := by
      intro a b h y hy
      subst h
      exact hy
    exact htr _ _ (add_sub_cancel_right d (r : ℤ)) _
      (hz _ _ (show (d + (r : ℤ) - (r : ℤ)) + ((0 : ℕ) : ℤ) =
        (d + (r : ℤ) + 0) - (r : ℤ) by omega) _ h0)
  have hCastZero : ∀ (a b : ℤ) (h : a = b) (f : rationalChowGroup P.X d →ₗ[ℚ]
      rationalChowGroup (Z₀.openComplement P).1.X a), f topClass = 0 →
      (cast (congrArg (fun e => rationalChowGroup P.X d →ₗ[ℚ]
        rationalChowGroup (Z₀.openComplement P).1.X e) h) f) topClass = 0 := by
    intro a b h f hf
    subst h
    exact hf
  obtain ⟨γ, hγ₀⟩ := (hexact topClass).1 (hCastZero _ _ (Int.add_zero d) _ hResZero)
  have hγ : chowProperPushforward K d hZ hP (Z₀.inclusionOver P) hi γ = topClass := by
    rw [chowProperPushforward_def]
    exact hγ₀
  -- Step 2: By `topChernProjection`, `q_* topClass = α`. Pulling `topClass = i_* γ` back along
  -- `j : V ↪ P` and using `hZ₀_eq_zero` and `hTwistingTrivOnV` gives
  -- `π^* (c_r(E) ∩ α) = (s₀)_* α`.
  have hProj : chowProperPushforward K d hP hX q hqProper topClass = α :=
    topChernProjection X hX r E bundle.rank_eq d α
  have hPullEq : rationalChowReindex (by omega)
      (rationalChowFlatPullback hV hX π hπFlat r hπDim (d - (r : ℤ))
        (chernOperationsDMStacks X hX E r bundle.rank_eq r d α)) =
      rationalChowReindex (Int.add_zero d).symm
        (chowProperPushforward K d hX hV s₀ hs₀Proper α) := by
    have htw : rationalChowFlatPullback hV hP j hj 0 hj0 d topClass =
        rationalChowReindex (by omega)
          (rationalChowFlatPullback hV hX π hπFlat r hπDim (d - (r : ℤ))
            (chernOperationsDMStacks X hX E r bundle.rank_eq r d α)) :=
      hTwistingTrivOnV hj hj0 d α
    refine htw.symm.trans ?_
    rw [← hγ, hZ₀_eq_zero hZ hi hj hj0 d γ, hγ, hProj]
  -- Step 3: Apply `rationalChowZeroSectionGysin = (π^*)⁻¹` to both sides!
  have hKey : rationalChowReindex (by omega)
      (chowProperPushforward K d hX hV s₀ hs₀Proper α) =
      rationalChowFlatPullback hV hX π hπFlat r hπDim (d - (r : ℤ))
        (chernOperationsDMStacks X hX E r bundle.rank_eq r d α) := by
    have h1 := congrArg (rationalChowReindex (by omega : d + 0 = d - (r : ℤ) + (r : ℤ))) hPullEq.symm
    simpa only [rationalChowReindex_trans, rationalChowReindex_rfl] using h1
  have h2 : rationalChowZeroSectionGysin X hX r E bundle hV hπFlat hπDim (d - (r : ℤ))
        (rationalChowFlatPullback hV hX π hπFlat r hπDim (d - (r : ℤ))
          (chernOperationsDMStacks X hX E r bundle.rank_eq r d α)) =
      chernOperationsDMStacks X hX E r bundle.rank_eq r d α := by
    rw [rationalChowZeroSectionGysin_def]
    exact LinearEquiv.symm_apply_apply _ _
  exact (congrArg (rationalChowZeroSectionGysin X hX r E bundle hV hπFlat hπDim
    (d - (r : ℤ))) hKey).trans h2

end HodgeAtoms.Stack
