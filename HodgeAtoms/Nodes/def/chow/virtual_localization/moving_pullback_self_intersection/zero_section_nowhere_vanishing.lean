module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionSectionSigma
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_self_intersection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.twisting_trivial_on_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.sigma_closed_immersion

/-!
# Zero-section self-intersection formula reduced solely to the nowhere-vanishing section on `P  Z₀`

Combines:
1. `projectiveCompletionSectionSigma_isClosedImmersion` & `projectiveCompletionZeroSectionSubstack_exists`
   (constructing `Z₀ ⊂ P = P_X(E ⊕ 𝒪_X)` with `eZ : X ≃ Z₀` over `σ = j ∘ s₀`),
2. `projectiveCompletion_hZ₀_eq_zero` (discharging `hZ₀_eq_zero`),
3. `projectiveCompletion_twistingTrivOnV` (discharging `hTwistingTrivOnV`), and
4. `zeroSection_selfIntersection_eq_topChern_of_tautologicalSection`,

reducing Fulton Corollary 6.3 (`0^!_E ((s₀)_* α) = c_r(E) ∩ α`) solely to the existence of a
nowhere-vanishing section of `F = q^* E ⊗ 𝒪(1)` on `P  Z₀`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Fulton Corollary 6.3 (`0^!_E ((s₀)_* α) = c_r(E) ∩ α`) on a separated finite-type DM stack,
with `hZ₀_eq_zero` and `hTwistingTrivOnV` already discharged; only the nowhere-vanishing section
of `F = q^* E ⊗ 𝒪(1)` on `P  Z₀` remains as an explicit geometric input. -/
theorem zeroSection_selfIntersection_of_compl_sec {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford (bundleTotalSpace (W := X) hX.1 bundle).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (bundleTotalSpace (W := X) hX.1 bundle) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (bundleTotalSpace (W := X) hX.1 bundle))
    (hπFlat : IsFlatMorphismDMStacks (bundleProj (W := X) hX.1 bundle).left)
    (hπDim : IsPureRelativeDimensionDMStacks (bundleProj (W := X) hX.1 bundle).left r)
    (hs₀Proper : IsProperMorphismDMStacks hX hV (vectorBundleZeroSectionOver X hX.1 E bundle))
    (hComplSec :
      let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
      let q := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
      let taut := projectiveCompletionTaut X hX.1 E bundle.rank_eq
      let F := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
      let Z₀ := (projectiveCompletionZeroSectionSubstack_exists X hX r E bundle).choose
      let U := (Z₀.openComplement P).1
      let jU := (Z₀.openComplement P).2
      ∀ (hU : IsDeligneMumford U.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack U ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack U),
        ∃ (ξ : (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left F)).sections)
          (hlf : (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left F)).IsLocallyFree),
          IsNowhereVanishing ⟨U, hU⟩
            ⟨stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left F), hlf⟩ ξ)
    (d : ℤ) (α : rationalChowGroup X.X d) :
    rationalChowZeroSectionGysin X hX r E bundle hV hπFlat hπDim (d - (r : ℤ))
      (rationalChowReindex (by omega)
        (chowProperPushforward K d hX hV (vectorBundleZeroSectionOver X hX.1 E bundle) hs₀Proper α)) =
    chernOperationsDMStacks X hX E r bundle.rank_eq r d α := by
  let hZ₀Ex := projectiveCompletionZeroSectionSubstack_exists X hX r E bundle
  let Z₀ := hZ₀Ex.choose
  let eZ := hZ₀Ex.choose_spec.choose
  have heZEquiv : eZ.left.IsFiberwiseEquiv := hZ₀Ex.choose_spec.choose_spec.1
  have heZComp : CategoryStruct.comp (X := StackOver.toOver X)
      (Y := StackOver.toOver (Z₀.toStackOver (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1))
      (Z := StackOver.toOver (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1)
      eZ (Z₀.inclusionOver (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1) =
      projectiveCompletionSectionSigma X hX.1 E bundle.rank_eq bundle :=
    hZ₀Ex.choose_spec.choose_spec.2.1
  exact zeroSection_selfIntersection_eq_topChern_of_tautologicalSection
    X hX r E bundle hV hπFlat hπDim (vectorBundleZeroSectionOver X hX.1 E bundle) hs₀Proper Z₀
    hComplSec
    (projectiveCompletion_hZ₀_eq_zero X hX r E bundle hV hs₀Proper Z₀ eZ heZEquiv heZComp)
    (projectiveCompletion_twistingTrivOnV X hX r E bundle hV hπFlat hπDim)
    d α

end HodgeAtoms.Stack
