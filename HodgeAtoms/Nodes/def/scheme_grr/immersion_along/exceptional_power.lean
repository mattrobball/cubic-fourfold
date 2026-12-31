module

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.rule_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.ProjectiveCompletion Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u
namespace HodgeAtoms.SchemeGRR
attribute [local instance 10000] HasDerivedCategory.standard

/-- Compute a localized power sum on the exceptional summand of the fibre cycle. -/
theorem exceptionalPowerSumCap (C : ChowSituation.{u}) {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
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
      ∀ (Q : DerivedCategory (blowupAtInfinity i.ker).Modules)
        (hQ : HasDefinedChernClasses Q)
        (hz : IsZero ((derivedPullback (t ≫ ιInf).toLRSHom.toShHom).obj Q))
        (F : DerivedCategory (projectiveCompletion B).Modules) (hF : HasDefinedChernClasses F)
        (ψ : (derivedPullback (d ≫ ιInf).toLRSHom.toShHom).obj Q ≅
          (derivedPullback φ.toLRSHom.toShHom).obj F) (p : ℕ),
        (modificationPowerSum C sX b hA i t hQ p
          (mem_range_strictTransformToFibreAtInfinity sX i) hz).cap g k α =
          chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - p)
          ((perfectPowerSumComponent C (π ≫ sZ) hF p).idRule C _ (gysinSystemOfInvertible C) u k γ) := by
  intro B b hA πInf ιInf t φ sZ y π u v hπ d w hφ Φ β₁ β₂ he hΦ γ Q hQ hz F hF ψ p
  set n := pullback.fst d w with hn
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  haveI := hreg.isFiniteLocallyFreeOfRank_conormalModule
  haveI := flat_projectiveCompletionProj B r
  haveI := locallyOfFiniteType_projectiveCompletionProj B r
  haveI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
  have hvanish : BivariantClass.VanishesOver
      (perfectPowerSumComponent C (modificationProjection sX b ≫ sX) hQ p) (t ≫ ιInf) :=
    Stacks.Chow.vanishesOver_perfectPowerSumClass_of_isZero C
      (modificationProjection sX b ≫ sX) (t ≫ ιInf) hQ p hz
  have hL := localizedModificationClass_cap_heq (gysinAtInfinityData C sX b hA) i t
    (mem_range_strictTransformToFibreAtInfinity sX i) hvanish g k α
  have hs₁ : n ≫ (d ≫ πInf ≫ sX) = ((n ≫ d) ≫ ιInf) ≫ (modificationProjection sX b ≫ sX) := by
    show n ≫ (d ≫ modificationProjectionAtInfinity sX b ≫ sX) =
      ((n ≫ d) ≫ modificationInclusionAtInfinity sX b) ≫ (modificationProjection sX b ≫ sX)
    simp only [Category.assoc]
  have hφs : φ ≫ (π ≫ sZ) = d ≫ πInf ≫ sX := by
    show φ ≫ (π ≫ (i ≫ sX)) = d ≫ πInf ≫ sX
    rw [reassoc_of% hφ, ← pullback.condition_assoc (f := πInf) (g := i)]
  have hs₂ : n ≫ (d ≫ πInf ≫ sX) = (n ≫ φ) ≫ (π ≫ sZ) := by
    rw [Category.assoc n φ, hφs]
  have hφ' : φ ≫ (π ≫ sZ) = (d ≫ ιInf) ≫ (modificationProjection sX b ≫ sX) := by
    rw [hφs]
    show d ≫ modificationProjectionAtInfinity sX b ≫ sX =
      (d ≫ modificationInclusionAtInfinity sX b) ≫ (modificationProjection sX b ≫ sX)
    simp only [Category.assoc]
  have hres := modificationRestriction_idRule_heq i
    (perfectPowerSumComponent C (modificationProjection sX b ≫ sX) hQ p) n k β₂
    (chowGroupCongr C hs₁ k β₂) (chowGroupCongr_heq C hs₁ k β₂).symm
  have hcong := BivariantClass.idRule_heq_congr
    (perfectPowerSumComponent C (modificationProjection sX b ≫ sX) hQ p)
    (Category.assoc n d ιInf) k (chowGroupCongr C hs₁ k β₂)
    (chowGroupCongr C (by rw [hs₁, Category.assoc n]) k β₂)
    ((chowGroupCongr_heq C hs₁ k β₂).trans (chowGroupCongr_heq C _ k β₂).symm)
  have htr := powerSumRuleIso C
    (modificationProjection sX b ≫ sX) (π ≫ sZ) hQ hF (d ≫ ιInf) φ hφ' ψ p n k
    (chowGroupCongr C (by rw [hs₁, Category.assoc n]) k β₂) (chowGroupCongr C hs₂ k β₂)
    ((chowGroupCongr_heq C _ k β₂).trans (chowGroupCongr_heq C hs₂ k β₂).symm)
  have hB : (modificationExtension i t (mem_range_strictTransformToFibreAtInfinity sX i)
        hvanish).cap w (k - 0)
        ((gysinAtInfinityData C sX b hA).bivariantClass.cap g k α) ≍
      (perfectPowerSumComponent C (π ≫ sZ) hF p).idRule C _ (gysinSystemOfInvertible C)
        (n ≫ φ) k (chowGroupCongr C hs₂ k β₂) := by
    refine (heq_map_index (α := fun n' ↦ chowGroup C (w ≫ πInf ≫ sX) n')
      (β := fun n' ↦ chowGroup C (n ≫ (d ≫ πInf ≫ sX)) (n' - (p : ℤ)))
      (sub_zero k) he fun n' x ↦
      (modificationExtension i t (mem_range_strictTransformToFibreAtInfinity sX i)
        hvanish).cap w n' x).trans ?_
    rw [closedCoverSum_apply, map_add, modificationExtension_cap_first,
      modificationExtension_cap_second]
    simp only [zero_add]
    exact hres.trans (hcong.trans htr)
  have hu : exceptionalBaseChangeMap πInf i g ≫ (y ≫ sZ) = n ≫ (d ≫ πInf ≫ sX) :=
    exceptionalBaseChangeMap_comp_structure πInf i g sX
  have hu' : exceptionalBaseChangeMap πInf i g ≫ (y ≫ sZ) = (n ≫ φ) ≫ (π ≫ sZ) := by
    rw [← hs₂]; exact hu
  have hΦ' : Φ ≫ (u ≫ π ≫ sZ) = (n ≫ φ) ≫ (π ≫ sZ) := by
    rw [← hs₂]; exact hΦ
  have hγeq : γ = chowPush C _ _ Φ hΦ' k (chowGroupCongr C hs₂ k β₂) :=
    (eq_of_heq (chowPush_heq C Φ hΦ' hΦ hs₂.symm rfl rfl
      (chowGroupCongr_heq C hs₂ k β₂))).symm
  have hΦq := exceptionalTestIso_hom_snd g φ hφ
  have hΦπ := exceptionalTestIso_hom_fst g φ hφ
  have step4 : chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - p)
        ((perfectPowerSumComponent C (π ≫ sZ) hF p).idRule C _ (gysinSystemOfInvertible C)
          u k γ) =
      chowPush C _ _ (exceptionalBaseChangeMap πInf i g) hu' (k - p)
        ((perfectPowerSumComponent C (π ≫ sZ) hF p).idRule C _ (gysinSystemOfInvertible C)
          (n ≫ φ) k (chowGroupCongr C hs₂ k β₂)) := by
    rw [hγeq, BivariantClass.idRule_chowPush C (gysinSystemOfInvertible C) _ _ _ Φ _ hΦq k
      (chowGroupCongr C hs₂ k β₂)]
    exact chowPush_comp C _ _ _ _ _ _ hΦπ _ _ _ (k - p) _
  refine eq_of_heq (hL.trans ?_)
  rw [step4]
  exact chowPush_heq C (exceptionalBaseChangeMap πInf i g) hu hu' hs₂ rfl (by ring) hB

end HodgeAtoms.SchemeGRR
