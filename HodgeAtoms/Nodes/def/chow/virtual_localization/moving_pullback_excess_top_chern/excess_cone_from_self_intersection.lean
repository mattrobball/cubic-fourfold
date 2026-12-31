module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.ordinary_excess_cone_gysin
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.cone_chart_api.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.ordinary_excess_cone_gysin.api

/-!
# Excess cone Gysin formula from zero-section self-intersection and flat-proper base change

Given a direct-sum vector bundle `W = V₁ ⊕ U` over a separated finite-type DM stack `M`
over a field `K`, flat-proper base change along the zero-section square `(V₁ → W) / (M → U)`
and the zero-section self-intersection formula `0^!_U ((s₀)_* α) = c_s(N) ∩ α` yield the
ordinary excess intersection formula `0^!_W (zero_* c) = c_s(N) ∩ (0^!_{V₁} c)`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Excess intersection Gysin identity on a direct-sum vector bundle `W = V₁ ⊕ U` over `M`:
if `0^!_{V₁} c = α`, then pushing `c` along `zero : V₁ ↪ W` and applying `0^!_W` yields
`c_s(N) ∩ α`. -/
theorem excessConeGysin_eq_topChern_of_selfIntersection
    {K : Type u} [Field K] (M : StackOver (Spec (CommRingCat.of K)))
    (hM : IsSeparatedDMFiniteType M)
    (r₁ s : ℕ)
    (M₁ N : StackFiniteLocallyFreeModule M.X)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 r₁ M₁)
    (VN : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 s N)
    (VS : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 (r₁ + s)
      (stackFiniteLocallyFree_biprod M₁ N))
    (hV : IsSeparatedDMFiniteType (bundleTotalSpace (W := M) hM.1 V₁))
    (hπ : IsFlatMorphismDMStacks (bundleProj (W := M) hM.1 V₁).left)
    (dπ : IsPureRelativeDimensionDMStacks (bundleProj (W := M) hM.1 V₁).left r₁)
    (hU : IsSeparatedDMFiniteType (bundleTotalSpace (W := M) hM.1 VN))
    (hπU : IsFlatMorphismDMStacks (bundleProj (W := M) hM.1 VN).left)
    (dπU : IsPureRelativeDimensionDMStacks (bundleProj (W := M) hM.1 VN).left s)
    (hW : IsSeparatedDMFiniteType (bundleTotalSpace (W := M) hM.1 VS))
    (hπW : IsFlatMorphismDMStacks (bundleProj (W := M) hM.1 VS).left)
    (dπW : IsPureRelativeDimensionDMStacks (bundleProj (W := M) hM.1 VS).left (r₁ + s))
    (pr₂ : StackOver.Hom (bundleTotalSpace (W := M) hM.1 VS) (bundleTotalSpace (W := M) hM.1 VN))
    (hpr₂ : IsFlatMorphismDMStacks pr₂.left)
    (dpr₂ : IsPureRelativeDimensionDMStacks pr₂.left r₁)
    (hCompIso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace (W := M) hM.1 VS).X.toSchPseudofunctor)
      (G := M.X.toSchPseudofunctor))
      (pr₂.left.vcomp (bundleProj (W := M) hM.1 VN).left)
      (bundleProj (W := M) hM.1 VS).left))
    (zero : StackOver.Hom (bundleTotalSpace (W := M) hM.1 V₁) (bundleTotalSpace (W := M) hM.1 VS))
    (hzeroProper : IsProperMorphismDMStacks hV hW zero)
    (s₀ : StackOver.Hom M (bundleTotalSpace (W := M) hM.1 VN))
    (hs₀Proper : IsProperMorphismDMStacks hM hU s₀)
    (v : ℤ)
    (hBaseChange : ∀ α : rationalChowGroup M.X v,
      chowProperPushforward K (v + (r₁ : ℤ)) hV hW zero hzeroProper
        (rationalChowFlatPullback hV hM (bundleProj (W := M) hM.1 V₁) hπ r₁ dπ v α) =
      rationalChowFlatPullback hW hU pr₂ hpr₂ r₁ dpr₂ v
        (chowProperPushforward K v hM hU s₀ hs₀Proper α))
    (hSelfInt : ∀ α : rationalChowGroup M.X v,
      rationalChowZeroSectionGysin M hM s N VN hU hπU dπU (v - (s : ℤ))
        (rationalChowReindex (by omega) (chowProperPushforward K v hM hU s₀ hs₀Proper α)) =
      chernOperationsDMStacks M hM N s VN.rank_eq s v α)
    (c : rationalChowGroup (bundleTotalSpace (W := M) hM.1 V₁).X (v + (r₁ : ℤ)))
    (α : rationalChowGroup M.X v)
    (hc : rationalChowZeroSectionGysin M hM r₁ M₁ V₁ hV hπ dπ v c = α) :
    rationalChowZeroSectionGysin M hM (r₁ + s) (stackFiniteLocallyFree_biprod M₁ N) VS
      hW hπW dπW (v - (s : ℤ))
      (rationalChowReindex (by omega)
        (chowProperPushforward K (v + (r₁ : ℤ)) hV hW zero hzeroProper c)) =
    chernOperationsDMStacks M hM N s VN.rank_eq s v α := by
  let V := bundleTotalSpace (W := M) hM.1 V₁
  let U := bundleTotalSpace (W := M) hM.1 VN
  let W := bundleTotalSpace (W := M) hM.1 VS
  let π := bundleProj (W := M) hM.1 V₁
  let πU := bundleProj (W := M) hM.1 VN
  let πW := bundleProj (W := M) hM.1 VS
  let β : rationalChowGroup M.X (v - (s : ℤ)) :=
    chernOperationsDMStacks M hM N s VN.rank_eq s v α
  -- Step 1: Invert `0^!_{V₁} c = α` to write `c = π^* α`.
  have hcEq : c = rationalChowFlatPullback hV hM π hπ r₁ dπ v α := by
    rw [rationalChowZeroSectionGysin_def] at hc
    have h' := (LinearEquiv.symm_apply_eq _).mp hc
    exact h'
  -- Step 2: Invert `0^!_U ((s₀)_* α) = β` to write `(s₀)_* α = πU^* β`.
  have hs₀Eq : rationalChowReindex (by omega : v = v - (s : ℤ) + (s : ℤ))
      (chowProperPushforward K v hM hU s₀ hs₀Proper α) =
      rationalChowFlatPullback hU hM πU hπU s dπU (v - (s : ℤ)) β := by
    have hsi := hSelfInt α
    rw [rationalChowZeroSectionGysin_def] at hsi
    have h' := (LinearEquiv.symm_apply_eq _).mp hsi
    exact h'
  have hs₀Raw : chowProperPushforward K v hM hU s₀ hs₀Proper α =
      rationalChowReindex (by omega : v - (s : ℤ) + (s : ℤ) = v)
        (rationalChowFlatPullback hU hM πU hπU s dπU (v - (s : ℤ)) β) := by
    have h1 := congrArg (rationalChowReindex (by omega : v - (s : ℤ) + (s : ℤ) = v)) hs₀Eq
    simpa only [rationalChowReindex_trans, rationalChowReindex_rfl] using h1
  -- Step 3: Compose flat pullbacks `pr₂^* ∘ πU^* = (pr₂ ∘ πU)^* = πW^*`.
  let compHom : StackOver.Hom W M :=
    Over.homMk (pr₂.left ≫ πU.left) (by rw [Category.assoc, Over.w πU, Over.w pr₂])
  obtain ⟨hCompFlat, hCompDim, hComp⟩ :=
    rationalChowFlatPullback_comp hW hU hM pr₂ πU hpr₂ hπU r₁ s dpr₂ dπU (v - (s : ℤ))
  have dπW' : IsPureRelativeDimensionDMStacks πW.left (s + r₁) := Nat.add_comm r₁ s ▸ dπW
  have hIsoPB : rationalChowFlatPullback hW hM compHom hCompFlat (s + r₁) hCompDim (v - (s : ℤ)) =
      rationalChowFlatPullback hW hM πW hπW (s + r₁) dπW' (v - (s : ℤ)) :=
    dmFlatPullbackIsoInvariance hW hM compHom πW hCompIso.some hCompFlat hπW (s + r₁)
      hCompDim dπW' (v - (s : ℤ))
  have hCast : ∀ (n : ℕ) (e : n = r₁ + s) (d : IsPureRelativeDimensionDMStacks πW.left n),
      rationalChowReindex (by omega : v - (s : ℤ) + (n : ℤ) = v - (s : ℤ) + ((r₁ + s : ℕ) : ℤ))
        (rationalChowFlatPullback hW hM πW hπW n d (v - (s : ℤ)) β) =
      rationalChowFlatPullback hW hM πW hπW (r₁ + s) dπW (v - (s : ℤ)) β := by
    intro n e d
    subst e
    exact rationalChowReindex_rfl _
  -- Step 4: Chain flat-proper base change with `hs₀Raw` and `hComp` + `hIsoPB`.
  have hPush : rationalChowReindex (by omega : v + (r₁ : ℤ) = v - (s : ℤ) + ((r₁ + s : ℕ) : ℤ))
      (chowProperPushforward K (v + (r₁ : ℤ)) hV hW zero hzeroProper c) =
      rationalChowFlatPullback hW hM πW hπW (r₁ + s) dπW (v - (s : ℤ)) β := by
    rw [hcEq, hBaseChange α, hs₀Raw]
    have hReindexPB : ∀ {a b : ℤ} (e : a = b) (z : rationalChowGroup U.X a),
        rationalChowFlatPullback hW hU pr₂ hpr₂ r₁ dpr₂ b (rationalChowReindex e z) =
        rationalChowReindex (by omega : a + (r₁ : ℤ) = b + (r₁ : ℤ))
          (rationalChowFlatPullback hW hU pr₂ hpr₂ r₁ dpr₂ a z) := by
      intro a b e z
      subst e
      simp only [rationalChowReindex_rfl]
    have hC := hComp β
    rw [hReindexPB, rationalChowReindex_trans, ← hC, rationalChowReindex_trans]
    exact (congrArg (rationalChowReindex _) (LinearMap.congr_fun hIsoPB β)).trans
      (hCast (s + r₁) (Nat.add_comm _ _) dπW')
  -- Step 5: Apply `rationalChowZeroSectionGysin = (πW^*)⁻¹`.
  have h2 : rationalChowZeroSectionGysin M hM (r₁ + s) (stackFiniteLocallyFree_biprod M₁ N) VS
        hW hπW dπW (v - (s : ℤ))
        (rationalChowFlatPullback hW hM πW hπW (r₁ + s) dπW (v - (s : ℤ)) β) = β := by
    rw [rationalChowZeroSectionGysin_def]
    exact LinearEquiv.symm_apply_apply _ _
  exact (congrArg (rationalChowZeroSectionGysin M hM (r₁ + s)
    (stackFiniteLocallyFree_biprod M₁ N) VS hW hπW dπW (v - (s : ℤ))) hPush).trans h2

/-- Assembly of `OrdinaryExcessConeGysin` for a `BehrendFantechiConeWitness H` from the
direct-sum vector bundle geometry and the zero-section self-intersection formula on `N`:
extracts `(hV, hπ, dπ)` and `0^!_{V₁} [cone] = [M]^{vir}` via `behrendFantechiVirtualClass_eq`
and applies `excessConeGysin_eq_topChern_of_selfIntersection`. -/
theorem ordinaryExcessConeGysin_of_directSum_and_selfIntersection
    {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
    {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (N : StackFiniteLocallyFreeModule M.X) (s : ℕ)
    (hr : ∀ (x : Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor) (pt : x.base),
      (N.pullback x).rank pt = s)
    (VN : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 s N)
    (VS : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 (r₁ + s)
      (stackFiniteLocallyFree_biprod H.M₁ N))
    (hU : IsSeparatedDMFiniteType (bundleTotalSpace (W := M) hM.1 VN))
    (hπU : IsFlatMorphismDMStacks (bundleProj (W := M) hM.1 VN).left)
    (dπU : IsPureRelativeDimensionDMStacks (bundleProj (W := M) hM.1 VN).left s)
    (hW : IsSeparatedDMFiniteType (bundleTotalSpace (W := M) hM.1 VS))
    (hπW : IsFlatMorphismDMStacks (bundleProj (W := M) hM.1 VS).left)
    (dπW : IsPureRelativeDimensionDMStacks (bundleProj (W := M) hM.1 VS).left (r₁ + s))
    (pr₁ : StackOver.Hom (bundleTotalSpace (W := M) hM.1 VS)
      (bundleTotalSpace (W := M) hM.1 H.V₁))
    (pr₂ : StackOver.Hom (bundleTotalSpace (W := M) hM.1 VS)
      (bundleTotalSpace (W := M) hM.1 VN))
    (hpr₂ : IsFlatMorphismDMStacks pr₂.left)
    (dpr₂ : IsPureRelativeDimensionDMStacks pr₂.left r₁)
    (zero : StackOver.Hom (bundleTotalSpace (W := M) hM.1 H.V₁)
      (bundleTotalSpace (W := M) hM.1 VS))
    (hV : IsSeparatedDMFiniteType (bundleTotalSpace (W := M) hM.1 H.V₁))
    (proper : IsProperMorphismDMStacks hV hW zero)
    (hCart : IsTwoCartesian pr₁.left pr₂.left (bundleProj (W := M) hM.1 H.V₁).left
      (bundleProj (W := M) hM.1 VN).left)
    (hComp₁ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace (W := M) hM.1 VS).X.toSchPseudofunctor)
      (G := M.X.toSchPseudofunctor))
      (pr₁.left.vcomp (bundleProj (W := M) hM.1 H.V₁).left)
      (bundleProj (W := M) hM.1 VS).left))
    (hComp₂ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace (W := M) hM.1 VS).X.toSchPseudofunctor)
      (G := M.X.toSchPseudofunctor))
      (pr₂.left.vcomp (bundleProj (W := M) hM.1 VN).left)
      (bundleProj (W := M) hM.1 VS).left))
    (hZero₁ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace (W := M) hM.1 H.V₁).X.toSchPseudofunctor)
      (G := (bundleTotalSpace (W := M) hM.1 H.V₁).X.toSchPseudofunctor))
      (zero.left.vcomp pr₁.left) (𝟙 (bundleTotalSpace (W := M) hM.1 H.V₁).X.toSchPseudofunctor)))
    (hZero₂ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace (W := M) hM.1 H.V₁).X.toSchPseudofunctor)
      (G := (bundleTotalSpace (W := M) hM.1 VN).X.toSchPseudofunctor))
      (zero.left.vcomp pr₂.left) ((bundleProj (W := M) hM.1 H.V₁).left.vcomp VN.zero)))
    (s₀ : StackOver.Hom M (bundleTotalSpace (W := M) hM.1 VN))
    (hs₀Proper : IsProperMorphismDMStacks hM hU s₀)
    (hBaseChange : ∀ (hπ : IsFlatMorphismDMStacks (bundleProj (W := M) hM.1 H.V₁).left)
      (dπ : IsPureRelativeDimensionDMStacks (bundleProj (W := M) hM.1 H.V₁).left r₁)
      (α : rationalChowGroup M.X (b + (r₀ : ℤ) - r₁)),
      chowProperPushforward k (b + (r₀ : ℤ) - r₁ + (r₁ : ℤ)) hV hW zero proper
        (rationalChowFlatPullback hV hM (bundleProj (W := M) hM.1 H.V₁) hπ r₁ dπ
          (b + (r₀ : ℤ) - r₁) α) =
      rationalChowFlatPullback hW hU pr₂ hpr₂ r₁ dpr₂ (b + (r₀ : ℤ) - r₁)
        (chowProperPushforward k (b + (r₀ : ℤ) - r₁) hM hU s₀ hs₀Proper α))
    (hSelfInt : ∀ α : rationalChowGroup M.X (b + (r₀ : ℤ) - r₁),
      rationalChowZeroSectionGysin M hM s N VN hU hπU dπU (b + (r₀ : ℤ) - r₁ - (s : ℤ))
        (rationalChowReindex (by omega)
          (chowProperPushforward k (b + (r₀ : ℤ) - r₁) hM hU s₀ hs₀Proper α)) =
      chernOperationsDMStacks M hM N s VN.rank_eq s (b + (r₀ : ℤ) - r₁) α) :
    OrdinaryExcessConeGysin H N s hr
      (chernOperationsDMStacks M hM N s hr s (b + (r₀ : ℤ) - r₁)
        (behrendFantechiVirtualClass hM hB p E H)) := by
  let hBundle := H.bundleEq
  let hProj := H.projectionEq
  let hProjLeft : (hBundle ▸ H.presentation.projection).left = H.V₁.proj := congrArg (·.left) hProj
  have hπ : IsFlatMorphismDMStacks (bundleProj (W := M) hM.1 H.V₁).left :=
    Eq.mp (congrArg IsFlatMorphismDMStacks hProjLeft)
      (Eq.rec (motive := fun Y (e : H.presentation.bundle = Y) =>
        IsFlatMorphismDMStacks (e ▸ H.presentation.projection).left)
        H.presentation.projectionFlat hBundle)
  have dπ : IsPureRelativeDimensionDMStacks (bundleProj (W := M) hM.1 H.V₁).left r₁ :=
    Eq.mp (congrArg (fun f => IsPureRelativeDimensionDMStacks f r₁) hProjLeft)
      (Eq.rec (motive := fun Y (e : H.presentation.bundle = Y) =>
        IsPureRelativeDimensionDMStacks (e ▸ H.presentation.projection).left r₁)
        H.presentation.projectionDim hBundle)
  have hBF : rationalChowZeroSectionGysin M hM r₁ H.M₁ H.V₁ hV hπ dπ (b + (r₀ : ℤ) - r₁)
      (closedSubstackFundamentalChowClass (bundleTotalSpace (W := M) hM.1 H.V₁) hV
        (cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) H.bundleEq)
          (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left))
        (b + (r₀ : ℤ) - r₁ + (r₁ : ℤ))) =
      behrendFantechiVirtualClass hM hB p E H := by
    have h1 := behrendFantechiVirtualClass_eq hM hB p E H
    rw [coneChartZeroSectionClass_eq] at h1
    exact h1.symm
  refine (ordinaryExcessConeGysin_iff H N s hr _).mpr ?_
  refine ⟨hV, hπ, dπ, VN, VS, hU, hπU, dπU, hW, hπW, dπW, pr₁, pr₂, zero, proper,
    hCart, hComp₁, hZero₁, hZero₂, ?_, hBF⟩
  exact (excessConeGysin_eq_topChern_of_selfIntersection M hM r₁ s H.M₁ N H.V₁ VN VS
    hV hπ dπ hU hπU dπU hW hπW dπW pr₂ hpr₂ dpr₂ hComp₂ zero proper s₀ hs₀Proper
    (b + (r₀ : ℤ) - r₁) (hBaseChange hπ dπ) hSelfInt _ _ hBF).symm

end HodgeAtoms.Stack
