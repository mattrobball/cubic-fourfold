module

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.ProjectiveCompletion Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u
namespace HodgeAtoms.SchemeGRR
attribute [local instance 10000] HasDerivedCategory.standard

/-- After decomposing the specialization of a test cycle on the fibre at infinity into strict and exceptional parts, the virtual normal cone action is the pushforward of the restriction of the exceptional part to the normal cone. -/
theorem coneRestrictionCycle (C : ChowSituation.{u}) {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g]
    (k : ℤ) (α : chowGroup C (g ≫ sX) k) :
    letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
    letI := hreg.isFiniteLocallyFreeOfRank_conormalModule
    let b := blowupAtInfinityToProjectiveLineProduct i.ker sX
    let hA := isIso_pullback_snd_blowupAtInfinityToProjectiveLineProduct i.ker sX
    let πInf := modificationProjectionAtInfinity sX b
    let t := strictTransformToFibreAtInfinity sX i
    let d := pullback.fst πInf i
    let w := pullback.fst πInf g
    ∀ (β₁ : chowGroup C (pullback.fst t w ≫ t ≫ πInf ≫ sX) k)
      (β₂ : chowGroup C (pullback.fst d w ≫ d ≫ πInf ≫ sX) k),
      (gysinAtInfinityClass C sX b hA).cap g k α ≍
        closedCoverPullbackSum C (πInf ≫ sX) t d _ rfl w k (β₁, β₂) →
      let M := VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion
      letI := locallyOfFiniteType_normalConeToBase C sX i
      letI := VirtualNormalBundle.isIso_normalConeEmbedding_ofIsRegularImmersion hreg.isRegularImmersion
      (virtualNormalConeClass C (i ≫ sX) sX i rfl M).cap g k α ≍
      chowPush C (pullback.fst (M.normalConeEmbedding ≫ M.projection ≫ i) g ≫
          (Stacks.Conormal.normalConeToBase i ≫ i ≫ sX))
        (pullback.fst (M.projection ≫ i) g ≫ (M.projection ≫ i ≫ sX))
        (bivariantPushforwardBaseChange M.normalConeEmbedding (M.projection ≫ i) g)
        (bivariantPushforwardBaseChange_comp_structure
          (by rw [M.normalConeEmbedding_projection_assoc]) (M.projection ≫ i) g) k
        (chowGroupRestrict C _ _ (normalConeTestToExceptional sX i g M)
          (normalConeTestToExceptional_comp_projection_assoc sX i g M sX) k β₂) := by
  dsimp only
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  intro β₁ β₂ he
  haveI := locallyOfFiniteType_normalConeToBase C sX i
  have hL := virtualNormalConeClass_cap_heq C (i ≫ sX) sX i rfl (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion) g k α
  have hF := heq_map_index (sub_zero k) he (fun n x ↦
    properChowPushforward C
      (pullback.fst ((VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).normalConeEmbedding ≫ (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).projection ≫ i) g ≫
        (Stacks.Conormal.normalConeToBase i ≫ (i ≫ sX)))
      (pullback.fst ((VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).projection ≫ i) g ≫ ((VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).projection ≫ (i ≫ sX)))
      (bivariantPushforwardBaseChange (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).normalConeEmbedding ((VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).projection ≫ i) g)
      (bivariantPushforwardBaseChange_comp_structure
        (by rw [(VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).normalConeEmbedding_projection_assoc]) ((VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).projection ≫ i) g)
      (n + ((0 : ℕ) : ℤ)) (properPushforwardDescends C _ _ _ _ _)
      (flatPullbackChow C
        (pullback.fst ((VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).normalConeEmbedding ≫ (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).projection ≫ i) g ≫
          (Stacks.Conormal.normalConeToBase i ≫ (i ≫ sX)))
        (pullback.fst (modificationProjectionAtInfinity sX
            (blowupAtInfinityToProjectiveLineProduct i.ker sX)) g ≫
          (modificationProjectionAtInfinity sX
            (blowupAtInfinityToProjectiveLineProduct i.ker sX) ≫ sX))
        (normalConeTestMap sX i (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion) g)
        (normalConeTestMap_comp_structureMorphism (i ≫ sX) sX i rfl (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion) g) 0
        (relativeDimension_of_isOpenImmersion _) n (flatPullbackDescends C _ _ _ _ _ _ _) x))
  have key := fun γ' : chowGroup C (pullback.fst
        (modificationProjectionAtInfinity sX (blowupAtInfinityToProjectiveLineProduct i.ker sX)) g ≫
        modificationProjectionAtInfinity sX (blowupAtInfinityToProjectiveLineProduct i.ker sX) ≫ sX) k ↦
    heq_chowGroupRestrict_flatPullbackChow C _ _ (normalConeTestMap sX i (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion) g)
      (normalConeTestMap_comp_structureMorphism (i ≫ sX) sX i rfl (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion) g)
      (relativeDimension_of_isOpenImmersion _) k (flatPullbackDescends C _ _ _ _ _ _ _) γ'
  have h₁ := key (chowPush C _ _
    (pullback.snd (strictTransformToFibreAtInfinity sX i)
      (pullback.fst (modificationProjectionAtInfinity sX
        (blowupAtInfinityToProjectiveLineProduct i.ker sX)) g))
    (pullbackSnd_comp_structureMorphism rfl _) k β₁)
  rw [chowGroupRestrict_properChowPushforward_eq_zero] at h₁
  swap
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨c, hc⟩
    refine Set.disjoint_left.mp (disjoint_range_strictTransformToFibreAtInfinity sX i)
      ⟨(pullback.fst (strictTransformToFibreAtInfinity sX i) (pullback.fst
        (modificationProjectionAtInfinity sX (blowupAtInfinityToProjectiveLineProduct i.ker sX)) g)).base a, rfl⟩
      ⟨(pullback.fst ((VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).normalConeEmbedding ≫ (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).projection ≫ i) g).base c, ?_⟩
    have hh := congrArg (fun x ↦ (pullback.fst
      (modificationProjectionAtInfinity sX (blowupAtInfinityToProjectiveLineProduct i.ker sX)) g).base x) hc
    simp only at hh
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← pullback.condition] at hh
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hh, pullback.lift_fst]
  have hpart₁ := chowGroup_eq_zero_of_heq_zero C (by ring) h₁.symm
  have h₂ := key (chowPush C _ _
    (pullback.snd (pullback.fst (modificationProjectionAtInfinity sX
        (blowupAtInfinityToProjectiveLineProduct i.ker sX)) i)
      (pullback.fst (modificationProjectionAtInfinity sX
        (blowupAtInfinityToProjectiveLineProduct i.ker sX)) g))
    (pullbackSnd_comp_structureMorphism rfl _) k β₂)
  have h₃ := chowGroupRestrict_properChowPushforward_of_comp_eq C
    (pullback.fst (pullback.fst (modificationProjectionAtInfinity sX
          (blowupAtInfinityToProjectiveLineProduct i.ker sX)) i)
        (pullback.fst (modificationProjectionAtInfinity sX
          (blowupAtInfinityToProjectiveLineProduct i.ker sX)) g) ≫
      pullback.fst (modificationProjectionAtInfinity sX
          (blowupAtInfinityToProjectiveLineProduct i.ker sX)) i ≫
        modificationProjectionAtInfinity sX (blowupAtInfinityToProjectiveLineProduct i.ker sX) ≫ sX)
    (pullback.fst (modificationProjectionAtInfinity sX
          (blowupAtInfinityToProjectiveLineProduct i.ker sX)) g ≫
      modificationProjectionAtInfinity sX (blowupAtInfinityToProjectiveLineProduct i.ker sX) ≫ sX)
    (pullback.fst ((VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).normalConeEmbedding ≫ (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).projection ≫ i) g ≫
      (Stacks.Conormal.normalConeToBase i ≫ i ≫ sX))
    (pullback.snd (pullback.fst (modificationProjectionAtInfinity sX
          (blowupAtInfinityToProjectiveLineProduct i.ker sX)) i)
      (pullback.fst (modificationProjectionAtInfinity sX
          (blowupAtInfinityToProjectiveLineProduct i.ker sX)) g))
    (pullbackSnd_comp_structureMorphism rfl _)
    (normalConeTestMap sX i (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion) g)
    (normalConeTestMap_comp_structureMorphism (i ≫ sX) sX i rfl (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion) g)
    (normalConeTestToExceptional sX i g (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion))
    (normalConeTestToExceptional_comp_projection_assoc sX i g (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion) sX)
    (normalConeTestToExceptional_snd sX i g (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion)) k (properPushforwardDescends C _ _ _ _ _) β₂
  rw [h₃] at h₂
  refine hL.trans (hF.trans ?_)
  simp only [closedCoverSum_apply, map_add, hpart₁, zero_add]
  exact properChowPushforward_heq_congr C _ _ _ _ (by ring) _ _ _ _ h₂.symm

end HodgeAtoms.SchemeGRR
