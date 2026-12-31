module

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.cone_restrict
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.top_transport
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.ProjectiveCompletion Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u
namespace HodgeAtoms.SchemeGRR
attribute [local instance 10000] HasDerivedCategory.standard

/-- Compute regular Gysin on the exceptional summand by the top cap of the Koszul module. -/
theorem exceptionalGysinCap (C : ChowSituation.{u}) {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g]
    (k : ℤ) (α : chowGroup C (g ≫ sX) k) :
    letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
    letI := hreg.isFiniteLocallyFreeOfRank_conormalModule
    let B := dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).bundle
    let b := blowupAtInfinityToProjectiveLineProduct i.ker sX
    let hA := isIso_pullback_snd_blowupAtInfinityToProjectiveLineProduct i.ker sX
    let πInf := modificationProjectionAtInfinity sX b
    let ιInf := modificationInclusionAtInfinity sX b
    let t := strictTransformToFibreAtInfinity sX i
    let φ := (exceptionalFibreIsoProjectiveCompletion sX i hreg.isRegularImmersion).hom
    let sZ := i ≫ sX
    let y := pullback.fst i g
    let π := projectiveCompletionProj B
    letI := flat_projectiveCompletionProj B r
    letI := locallyOfFiniteType_projectiveCompletionProj B r
    let u := pullback.snd y π
    let v := pullback.fst y π
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
    let hπ := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
    let d := pullback.fst πInf i
    let w := pullback.fst πInf g
    let hφ := exceptionalFibreIsoProjectiveCompletion_hom_projection sX i hreg.isRegularImmersion
    let Φ := (exceptionalTestIso g φ hφ).hom
    ∀ (β₁ : chowGroup C (pullback.fst t w ≫ t ≫ πInf ≫ sX) k)
      (β₂ : chowGroup C (pullback.fst d w ≫ d ≫ πInf ≫ sX) k),
      (gysinAtInfinityClass C sX b hA).cap g k α ≍
        closedCoverPullbackSum C (πInf ≫ sX) t d _ rfl w k (β₁, β₂) →
      ∀ (hΦ : Φ ≫ (u ≫ π ≫ sZ) = pullback.fst d w ≫ d ≫ πInf ≫ sX),
      let γ := chowPush C _ _ Φ hΦ k β₂
      (regularNormalGysinClass C sZ sX i rfl hreg).cap g k α = chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - r)
          (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (u ≫ π ≫ sZ)
            ((Scheme.Modules.pullback u).obj (koszulModule B)) k (Fin.last r) γ) := by
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  let := hreg.isFiniteLocallyFreeOfRank_conormalModule
  let M := VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion
  dsimp only
  intro β₁ β₂ hβ hΦ
  have hinj : Function.Injective (bundleFlatPullback C (i ≫ sX) (M.projection ≫ i ≫ sX) i
      M.projection rfl r (M.flat_projection_of_rank r) (M.relativeDimension_projection_of_rank r)
      (flatPullbackDescends C) g k) :=
    fun x y h ↦ (bijective_bundleFlatPullbackChow C (i ≫ sX) i M r g (k - r)).1
      ((chowGroupDegreeEquiv C _ _).injective (by rwa [bundleFlatPullback_apply,
        bundleFlatPullback_apply] at h))
  apply hinj
  refine (isVirtualNormalBundleClass_virtualNormalBundleClass C (i ≫ sX) sX i rfl M r g k α).trans ?_
  rw [bundleFlatPullback_apply]
  exact eq_of_heq ((coneRestrictionCycle C sX i hreg g k α β₁ β₂ hβ).trans
    ((exceptionalTopTransport C sX i hreg g k β₂ hΦ).symm.trans
      (chowGroupDegreeEquiv_heq C _ _ _).symm))

end HodgeAtoms.SchemeGRR
