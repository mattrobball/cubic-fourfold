module

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.bundle
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.gysin
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.exceptional_power

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.ProjectiveCompletion Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u
namespace HodgeAtoms.SchemeGRR
attribute [local instance 10000] HasDerivedCategory.standard

/-- Specialize a test cycle to one cycle on the exceptional completion. The power sum and the
normal Gysin action are recovered by pushforward from the same cycle. -/
theorem deformPowerSumCycle (C : ChowSituation.{u}) {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] [CompactSpace X] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g]
    [CompactSpace V]
    (G : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
    (hG : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj
      ((Scheme.Modules.pushforward i).obj G))) (p : ℕ)
    (k : ℤ) (α : chowGroup C (g ≫ sX) k) :
    letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
    letI := hreg.isFiniteLocallyFreeOfRank_conormalModule
    let B := dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).bundle
    let sZ := i ≫ sX
    let y := pullback.fst i g
    let π := projectiveCompletionProj B
    letI := flat_projectiveCompletionProj B r
    letI := locallyOfFiniteType_projectiveCompletionProj B r
    let u := pullback.snd y π
    let v := pullback.fst y π
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
    let hπ := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
    ∃ (c : BivariantClass C (gysinSystemOfInvertible C) sZ sX i rfl p)
      (hF : HasDefinedChernClasses ((DerivedCategory.singleFunctor (projectiveCompletion B).Modules 0).obj
      ((Scheme.Modules.pushforward (Stacks.ProjectiveCompletion.zeroSection B)).obj
        ((Scheme.Modules.pullback (Stacks.ProjectiveCompletion.zeroSection B ≫ projectiveCompletionProj B)).obj G))))
      (γ : chowGroup C (u ≫ π ≫ sZ) k),
      properPushforwardChowCohomology C sX sZ i rfl c = perfectPowerSumComponent C sX hG p ∧
      c.cap g k α = chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - p)
          ((perfectPowerSumComponent C (π ≫ sZ) hF p).idRule C _ (gysinSystemOfInvertible C) u k γ) ∧
      (regularNormalGysinClass C sZ sX i rfl hreg).cap g k α = chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - r)
          (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (u ≫ π ≫ sZ)
            ((Scheme.Modules.pullback u).obj (koszulModule B)) k (Fin.last r) γ) := by
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  let := hreg.isFiniteLocallyFreeOfRank_conormalModule
  obtain ⟨Q, hQ, hF, hz, ⟨e₀⟩, ⟨ψ⟩⟩ := bundleDeformation C sX i hreg G
  let b := blowupAtInfinityToProjectiveLineProduct i.ker sX
  let hA := isIso_pullback_snd_blowupAtInfinityToProjectiveLineProduct i.ker sX
  let πInf := modificationProjectionAtInfinity sX b
  let t := strictTransformToFibreAtInfinity sX i
  let d := pullback.fst πInf i
  let w := pullback.fst πInf g
  let hT := mem_range_strictTransformToFibreAtInfinity sX i
  let δ := (gysinAtInfinityClass C sX b hA).cap g k α
  obtain ⟨⟨β₁, β₂⟩, he⟩ := surjective_closedCoverPullbackSum C (πInf ≫ sX) t d _ rfl
    (range_union_range_pullbackFst_eq_univ i t hT) w k (chowGroupDegreeEquiv C _ (sub_zero k) δ)
  have heq := (chowGroupDegreeEquiv_heq C _ (sub_zero k) δ).symm.trans (heq_of_eq he.symm)
  let φ := (exceptionalFibreIsoProjectiveCompletion sX i hreg.isRegularImmersion).hom
  let hφ := exceptionalFibreIsoProjectiveCompletion_hom_projection sX i hreg.isRegularImmersion
  let Φ := (exceptionalTestIso g φ hφ).hom
  let B := dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).bundle
  let π := projectiveCompletionProj B
  let := locallyOfFiniteType_projectiveCompletionProj B r
  let y := pullback.fst i g
  let u := pullback.snd y π
  have hΦ : Φ ≫ (u ≫ π ≫ i ≫ sX) = pullback.fst d w ≫ d ≫ πInf ≫ sX := by
    rw [← pullback_fst_comp_eq_pullback_snd_comp C (i ≫ sX) (y ≫ i ≫ sX) y rfl B,
      ← Category.assoc, exceptionalTestIso_hom_fst]
    exact exceptionalBaseChangeMap_comp_structure πInf i g sX
  refine ⟨modificationPowerSum C sX b hA i t hQ p hT hz, hF, chowPush C _ _ Φ hΦ k β₂, ?_, ?_, ?_⟩
  · refine (properPushforwardChowCohomology_modificationPowerSum C sX b hA i t hQ p hT hz).trans ?_
    have hP := perfectPowerSum_eq_of_iso C sX (hQ.derivedPullback (modificationSectionAtZero sX b
      (isIso_modificationFibreAtZeroProjection sX b hA))) hG e₀ p
    have hh := congrArg (fun a : TotalChowClass C sX => a p) hP
    exact hh
  · exact exceptionalPowerSumCap C sX i hreg g k α β₁ β₂ heq hΦ Q hQ hz _ hF ψ p
  · exact exceptionalGysinCap C sX i hreg g k α β₁ β₂ heq hΦ

end HodgeAtoms.SchemeGRR
