module

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.top_pull
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.ProjectiveCompletion Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u
namespace HodgeAtoms.SchemeGRR
attribute [local instance 10000] HasDerivedCategory.standard

/-- On the exceptional test, the signed Koszul top cap projected to the centre pulls back on the normal bundle to the pushforward of the restriction to the normal cone, in all ranks. -/
theorem exceptionalTopTransport (C : ChowSituation.{u}) {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g]
    (k : ℤ) :
    letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
    letI := hreg.isFiniteLocallyFreeOfRank_conormalModule
    let B := dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).bundle
    let b := blowupAtInfinityToProjectiveLineProduct i.ker sX
    let πInf := modificationProjectionAtInfinity sX b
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
    ∀ (β₂ : chowGroup C (pullback.fst d w ≫ d ≫ πInf ≫ sX) k),
      ∀ (hΦ : Φ ≫ (u ≫ π ≫ sZ) = pullback.fst d w ≫ d ≫ πInf ≫ sX),
      let γ := chowPush C _ _ Φ hΦ k β₂
      let M := VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion
      letI := locallyOfFiniteType_normalConeToBase C sX i
      letI := VirtualNormalBundle.isIso_normalConeEmbedding_ofIsRegularImmersion hreg.isRegularImmersion
      bundleFlatPullbackChow C (i ≫ sX) (M.projection ≫ i ≫ sX) i M.projection rfl r
        (M.flat_projection_of_rank r) (M.relativeDimension_projection_of_rank r)
        (flatPullbackDescends C) g (k - r)
        (chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - r)
          (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (u ≫ π ≫ sZ)
            ((Scheme.Modules.pullback u).obj (koszulModule B)) k (Fin.last r) γ)) ≍
      chowPush C (pullback.fst (M.normalConeEmbedding ≫ M.projection ≫ i) g ≫
          (Stacks.Conormal.normalConeToBase i ≫ i ≫ sX))
        (pullback.fst (M.projection ≫ i) g ≫ (M.projection ≫ i ≫ sX))
        (bivariantPushforwardBaseChange M.normalConeEmbedding (M.projection ≫ i) g)
        (bivariantPushforwardBaseChange_comp_structure
          (by rw [M.normalConeEmbedding_projection_assoc]) (M.projection ≫ i) g) k
        (chowGroupRestrict C _ _ (normalConeTestToExceptional sX i g M)
          (normalConeTestToExceptional_comp_projection_assoc sX i g M sX) k β₂) := by
  intro B b πInf φ sZ y π u v hπ d w hφ Φ β₂ hΦ γ M
  have := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  have := hreg.isFiniteLocallyFreeOfRank_conormalModule
  have := flat_projectiveCompletionProj B r
  have := locallyOfFiniteType_projectiveCompletionProj B r
  have := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
  have := locallyOfFiniteType_normalConeToBase C sX i
  have := VirtualNormalBundle.isIso_normalConeEmbedding_ofIsRegularImmersion
    hreg.isRegularImmersion
  have := M.flat_projection_of_rank r
  set V := complementOpenBaseChange y B
  set Ψ := bundleTestIsoComplement i hreg.isRegularImmersion g
  have H := topKoszulPull C (i ≫ sX) B r (y ≫ sZ) y rfl k γ
  have hcomp : bundleTestBaseChange i M.projection g =
      Ψ.hom ≫ (V.ι ≫ pullback.fst y (projectiveCompletionProj B)) := by
    rw [← Category.assoc, bundleTestIsoComplement_hom_ι, bundleTestToCompletion_fst]
  have hΨ : Ψ.hom ≫ (V.ι ≫ pullback.snd y (projectiveCompletionProj B) ≫
      projectiveCompletionProj B ≫ i ≫ sX) =
      pullback.fst (M.projection ≫ i) g ≫ M.projection ≫ i ≫ sX := by
    rw [bundleTestIsoComplement_hom_ι_assoc, bundleTestToCompletion_snd_assoc,
      normalBundleToCompletion_projection_assoc]
  have hΨ0 : AlgebraicGeometry.RelativeDimension Ψ.hom 0 :=
    relativeDimension_of_isOpenImmersion _
  have hVr := relativeDimension_complementOpenBaseChange y B r
  have := locallyOfFiniteType_bundleTestBaseChange i M.projection g
  have := flat_bundleTestBaseChange i M.projection (M.flat_projection_of_rank r) g
  unfold bundleFlatPullbackChow
  have hcs : (Ψ.hom ≫ (V.ι ≫ pullback.fst y (projectiveCompletionProj B))) ≫
      (y ≫ sZ) =
      pullback.fst (M.projection ≫ i) g ≫ M.projection ≫ i ≫ sX := by
    rw [← hcomp]
    exact bundleTestBaseChange_comp_structureMorphism i _ _ _ rfl g
  refine (flatPullbackChow_heq_congr C _ _ _ _ _ hcs hcomp (zero_add r).symm _
    (hΨ0.comp_of_flat _ _ hVr) rfl _ (flatPullbackDescends C _ _ _ _ _ _ _) _ _
    HEq.rfl).trans ?_
  refine (flatPullbackChow_comp C _ _ _ Ψ.hom _ hΨ (by rw [Category.assoc,
    pullback_fst_comp_eq_pullback_snd_comp C (i ≫ sX) (pullback.fst i g ≫ i ≫ sX)
      (pullback.fst i g) rfl B]) 0 r hΨ0 hVr (k - r)
    (flatPullbackDescends C _ _ _ _ _ _ _) (flatPullbackDescends C _ _ _ _ _ _ _)
    (flatPullbackDescends C _ _ _ _ _ _ _) _).symm.trans ?_
  refine (heq_chowGroupRestrict_flatPullbackChow C _ _ Ψ.hom hΨ hΨ0 _
    (flatPullbackDescends C _ _ _ _ _ _ _) _).symm.trans ?_
  refine (chowGroupRestrict_heq_of_eq C Ψ.hom Ψ.hom rfl rfl rfl hΨ hΨ (by ring) _ _
    H).trans (heq_of_eq ?_)
  have hΦ' : (exceptionalTestIso g φ hφ).hom ≫ (u ≫ π ≫ sZ) =
      pullback.fst d w ≫ d ≫ πInf ≫ sX := hΦ
  have hy' : γ = chowGroupRestrict C _ _ (exceptionalTestIso g φ hφ).inv
      (by rw [← hΦ', Iso.inv_hom_id_assoc]) k β₂ :=
    chowPushforwardOfIso_hom_eq_chowGroupRestrict C _ _ (exceptionalTestIso g φ hφ)
      hΦ' k β₂
  have hx := chowPushforwardOfIso_hom_eq_chowGroupRestrict C _ _
    (asIso (bivariantPushforwardBaseChange M.normalConeEmbedding (M.projection ≫ i) g))
    (bivariantPushforwardBaseChange_comp_structure
      (by rw [M.normalConeEmbedding_projection_assoc]) (M.projection ≫ i) g) k
    (chowGroupRestrict C _ _ (normalConeTestToExceptional sX i g M)
      (normalConeTestToExceptional_comp_projection_assoc sX i g M sX) k β₂)
  refine Eq.trans ?_ hx.symm
  change chowGroupRestrict C _ _ Ψ.hom hΨ k (chowGroupRestrict C _ _ V.ι rfl k γ) = _
  rw [chowGroupRestrict_comp, hy', chowGroupRestrict_comp]
  refine Eq.trans ?_ (chowGroupRestrict_comp C _ _ _ _ k _ _ _ β₂).symm
  have hcone : normalConeToExceptionalFibre sX i ≫ φ =
      M.normalConeEmbedding ≫ normalBundleToCompletion i hreg.isRegularImmersion :=
    normalConeToExceptionalFibre_comp_isoProjectiveCompletion_hom sX i
      hreg.isRegularImmersion
  have hmor : (Ψ.hom ≫ V.ι) ≫ (exceptionalTestIso g φ hφ).inv =
      (asIso (bivariantPushforwardBaseChange M.normalConeEmbedding
        (M.projection ≫ i) g)).inv ≫ normalConeTestToExceptional sX i g M := by
    rw [bundleTestIsoComplement_hom_ι, Iso.eq_inv_comp, asIso_hom,
      reassoc_of% (bivariantPushforwardBaseChange_comp_bundleTestToCompletion g φ hφ
        hcone), Iso.hom_inv_id, Category.comp_id]
  exact eq_of_heq (chowGroupRestrict_heq_of_eq C _ _ rfl rfl hmor _ _ rfl β₂ β₂
    HEq.rfl)

end HodgeAtoms.SchemeGRR
