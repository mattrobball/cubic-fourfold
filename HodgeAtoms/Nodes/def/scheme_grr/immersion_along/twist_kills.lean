module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The pulled back hyperplane class annihilates the signed Koszul top Chern cap of every cycle on a base changed projective completion. -/
theorem twistKillsKoszulTop (C : ChowSituation.{u}) {Z Y : Scheme.{u}} (sZ : Z ⟶ C.S)
    [LocallyOfFiniteType sZ] (y : Y ⟶ Z) [LocallyOfFiniteType y]
    (B : Z.Modules) (r : ℕ) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} B r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} B] (k : ℤ) :
    let π := projectiveCompletionProj B
    letI := flat_projectiveCompletionProj B r
    letI := locallyOfFiniteType_projectiveCompletionProj B r
    let u := pullback.snd y π
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
    ∀ (γ : chowGroup C (u ≫ π ≫ sZ) k) (b : ℤ) (hb : k - r = b + 1),
      (invCap C (u ≫ π ≫ sZ) ((Scheme.Modules.pullback u).obj (bundleTwist (completionModule B)))).capOnChow
        C (u ≫ π ≫ sZ) b (chowGroupCast C _ hb (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (u ≫ π ≫ sZ)
          ((Scheme.Modules.pullback u).obj (koszulModule B)) k (Fin.last r) γ)) = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, k = a + r := ⟨k - r, by omega⟩
  intro π u γ b hb
  let hflat := flat_projectiveCompletionProj B r
  let hlft := locallyOfFiniteType_projectiveCompletionProj B r
  let hr := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
  let q := u ≫ π ≫ sZ
  let v := pullback.fst y π
  let hq := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
  let hv := relativeDimension_pullback_fst_projectiveCompletionProj y B r
  let M := (Scheme.Modules.pullback u).obj (bundleTwist (completionModule B))
  let E := (Scheme.Modules.pullback u).obj (koszulModule B)
  have hrel := capOnChow_chernCap_koszulModule_baseChange C sZ (y ≫ sZ) y rfl B r
  have ht := isLocallyProjectiveTower_pullback_fst_projectiveCompletionProj y B r
  obtain ⟨β, rfl⟩ := ht.bundleMap_surjective C (affineBundleSurjectivity C)
    (y ≫ sZ) q hq hv a γ
  rw [map_zsmul, map_zsmul, bundleMap_apply, map_sum, map_sum, map_sum]
  refine (congrArg _ (Finset.sum_eq_zero ?_)).trans (smul_zero _)
  intro i _
  induction i using Fin.cases with
  | zero =>
    have hz (m : ℤ) (hm : m = a) (h : m + r = a + r + ↑(0 : ℕ))
        (x : chowGroup C (y ≫ sZ) m) :
        (invCap C q M).capOnChow C q b (chowGroupCast C q hb
          (GenuineChern.chernCap C r q E (a + r) (Fin.last r)
            (capPow C q (invCap C q M) 0 (m + r) (a + r) h
              (bundlePullback C (y ≫ sZ) q v hq r hv m x)))) = 0 := by
      subst m
      rw [capPow_zero_apply, chowGroupCast_rfl]
      exact hrel a b hb x
    exact hz _ (by simp) (by simp) (β 0)
  | succ j =>
    have hz (m : ℤ) (h : m + r = a + r + ((j.val + 1 : ℕ) : ℤ))
        (x : chowGroup C (y ≫ sZ) m) :
        GenuineChern.chernCap C r q E (a + r) (Fin.last r)
          (capPow C q (invCap C q M) (j.val + 1) (m + r) (a + r) h
            (bundlePullback C (y ≫ sZ) q v hq r hv m x)) = 0 := by
      refine chowGroup_eq_zero_of_heq_zero C (by simp only [Fin.val_last])
        ((chernCap_capPow_heq C _ _ r _ _ _ _ _ _ _).trans (heq_of_eq ?_))
      rw [capPow_succ_apply]
      refine (congrArg _ ?_).trans (map_zero _)
      exact hrel m _ (by simp only [Fin.val_last]; ring) x
    refine (congrArg _ ((congrArg _ ?_).trans (map_zero _))).trans (map_zero _)
    exact hz _ (by simp only [Fin.val_succ]; push_cast; ring) (β j.succ)

end HodgeAtoms.SchemeGRR
