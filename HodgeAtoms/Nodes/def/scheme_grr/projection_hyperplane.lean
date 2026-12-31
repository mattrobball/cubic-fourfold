module

public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.GysinChernCharacter
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterVectorBundle
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.FirstChernClassBivariant
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FlatAndRelativeDimension
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.TowerChow
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.FreeTower.IntegralModel
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.Injective
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.CapPowCommute
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.SmoothCapFundamentalProduct
import StacksFrontier.AlgebraicGeometry.Chow.ChernCapDivisorInduction
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistedInverseImageStructureSheaf
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.projection_hyperplane_above

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver relativeDimension_projectiveSpaceOver)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- **The hyperplane class on projective space (Stacks 02TW, rational form)**: for
`π : ℙⁿ_T ⟶ T`, a rational class `β` on `T`, and `H` the rational cap by
`c₁(𝒪(1))`, the proper pushforward `π_*(H^j ∩ π^*β)` is `β` when `j = n` and
`0` otherwise. On a homogeneous generator `q ⊗ α` the flat pullback, the cap
power, and the pushforward are identified with `bundleProjection` for
`invCap` of `𝒪(1)`; the cases `j < n`, `j = n`, and `j > n` are respectively
`Stacks.Chow.bundleProjection_eq_zero_of_lt`,
`Stacks.Chow.IsProjectiveTower.bundleProjection_self`, and
`HodgeAtoms.SchemeGRR.projectionHyperplaneAbove` for the projective tower
structure on `ℙⁿ_T ⟶ T`. -/
theorem projectionHyperplane (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (n : ℕ)
    [Flat (projectiveSpaceOver n T ↘ T)] [IsProper (projectiveSpaceOver n T ↘ T)]
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) (j : ℕ) :
    let π := projectiveSpaceOver n T ↘ T
    let H := rationalChowCap C (gysinSystemOfInvertible C) (π ≫ sT) 1
        ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C (π ≫ sT) (twistOver n T 1))
    rationalProperChowPushforward C (π ≫ sT) sT (f := π) rfl
      ((H ^ j) (flatPull C sT π n (relativeDimension_projectiveSpaceOver n T) β)) =
    if j = n then β else 0 := by
  haveI := GenuineChern.isInvertible_pullback (𝟙 (projectiveSpaceOver n T)) (twistOver n T 1)
  -- one-step cap identification
  have hcap1 : ∀ (a : ℤ) (x : chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) a),
      chowCohomologyCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
          (GenuineChern.firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)) a x =
        (invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)).capOnChow
          C ((projectiveSpaceOver n T ↘ T) ≫ sT) (a - 1)
          (chowGroupCast C ((projectiveSpaceOver n T ↘ T) ≫ sT) (show a = a - 1 + 1 by ring) x) := by
    intro a x
    have h1 := chowCohomologyCap_heq_idRule_ofGysinSystem C (gysinSystemOfInvertible C)
      ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
      (GenuineChern.firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)) a x
    have h2 := GenuineChern.idRule_firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT)
      (twistOver n T 1) (𝟙 (projectiveSpaceOver n T)) a
      (chowGroupCongr C (Category.id_comp ((projectiveSpaceOver n T ↘ T) ≫ sT)).symm a x)
    have harg : chowGroupCongr C (Category.id_comp ((projectiveSpaceOver n T ↘ T) ≫ sT)) (a - 1 + 1)
          (chowGroupCast C ((𝟙 (projectiveSpaceOver n T)) ≫ ((projectiveSpaceOver n T ↘ T) ≫ sT))
            (by omega : a = a - 1 + 1)
            (chowGroupCongr C (Category.id_comp ((projectiveSpaceOver n T ↘ T) ≫ sT)).symm a x)) =
        chowGroupCast C ((projectiveSpaceOver n T ↘ T) ≫ sT) (show a = a - 1 + 1 by ring) x := by
      apply eq_of_heq
      exact (chowGroupCongr_heq C _ _ _).trans
        ((chowGroupCast_heq C _ _ _).trans
          ((chowGroupCongr_heq C _ _ _).trans (chowGroupCast_heq C _ _ _).symm))
    have hcap : (invCap C ((𝟙 (projectiveSpaceOver n T)) ≫ ((projectiveSpaceOver n T ↘ T) ≫ sT))
          ((Scheme.Modules.pullback (𝟙 (projectiveSpaceOver n T))).obj (twistOver n T 1))).capOnChow
          C ((𝟙 (projectiveSpaceOver n T)) ≫ ((projectiveSpaceOver n T ↘ T) ≫ sT)) (a - 1)
          (chowGroupCast C ((𝟙 (projectiveSpaceOver n T)) ≫ ((projectiveSpaceOver n T ↘ T) ≫ sT))
            (by omega : a = a - 1 + 1)
            (chowGroupCongr C (Category.id_comp ((projectiveSpaceOver n T ↘ T) ≫ sT)).symm a x)) ≍
        (invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)).capOnChow
          C ((projectiveSpaceOver n T ↘ T) ≫ sT) (a - 1)
          (chowGroupCast C ((projectiveSpaceOver n T ↘ T) ≫ sT) (show a = a - 1 + 1 by ring) x) := by
      have hcong := invCap_capOnChow_congr C
        ((𝟙 (projectiveSpaceOver n T)) ≫ ((projectiveSpaceOver n T ↘ T) ≫ sT))
        ((Scheme.Modules.pullback (𝟙 (projectiveSpaceOver n T))).obj (twistOver n T 1))
        (twistOver n T 1)
        ((Scheme.Modules.pullbackId (projectiveSpaceOver n T)).app (twistOver n T 1)) (a - 1)
        (chowGroupCast C ((𝟙 (projectiveSpaceOver n T)) ≫ ((projectiveSpaceOver n T ↘ T) ≫ sT))
          (by omega : a = a - 1 + 1)
          (chowGroupCongr C (Category.id_comp ((projectiveSpaceOver n T ↘ T) ≫ sT)).symm a x))
      have hcomm := chowGroupCongr_invCap_capOnChow C (twistOver n T 1)
        (Category.id_comp ((projectiveSpaceOver n T ↘ T) ≫ sT)) (a - 1)
        (chowGroupCast C ((𝟙 (projectiveSpaceOver n T)) ≫ ((projectiveSpaceOver n T ↘ T) ≫ sT))
          (by omega : a = a - 1 + 1)
          (chowGroupCongr C (Category.id_comp ((projectiveSpaceOver n T ↘ T) ≫ sT)).symm a x))
      rw [harg] at hcomm
      exact (heq_of_eq hcong).trans
        ((chowGroupCongr_heq C _ _ _).symm.trans (heq_of_eq hcomm))
    exact eq_of_heq (h1.trans ((heq_of_eq h2).trans hcap))
  -- H^j on homogeneous input = capPow of invCap
  have hpow : ∀ (jj : ℕ) (a m : ℤ) (h : a = m + jj) (q : ℚ)
      (x : chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) a),
      ((rationalChowCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
          ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT)
            (twistOver n T 1))) ^ jj)
        (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) j)
          a (q ⊗ₜ[ℤ] x)) =
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) j)
        m (q ⊗ₜ[ℤ] capPow C ((projectiveSpaceOver n T ↘ T) ≫ sT)
          (invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)) jj a m h x) := by
    intro jj
    induction jj with
    | zero =>
      intro a m h q x
      have hm : m = a := by simp at h; exact h.symm
      subst hm
      simp [capPow_zero_apply]
    | succ jj ih =>
      intro a m h q x
      have hH1 : (rationalChowCap C (gysinSystemOfInvertible C)
            ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
            ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT)
              (twistOver n T 1)))
          (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) j)
            a (q ⊗ₜ[ℤ] x)) =
        DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) j)
          (a - 1) (q ⊗ₜ[ℤ] ((invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)).capOnChow
            C ((projectiveSpaceOver n T ↘ T) ≫ sT) (a - 1)
            (chowGroupCast C ((projectiveSpaceOver n T ↘ T) ≫ sT)
              (show a = a - 1 + 1 by ring) x))) := by
        rw [rationalChowCap_of_tmul, hcap1 a x]
        simp
      calc ((rationalChowCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
              ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT)
                (twistOver n T 1))) ^ (jj + 1))
            (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) j)
              a (q ⊗ₜ[ℤ] x))
          = ((rationalChowCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
              ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT)
                (twistOver n T 1))) ^ jj)
            ((rationalChowCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
              ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT)
                (twistOver n T 1)))
            (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) j)
              a (q ⊗ₜ[ℤ] x))) := by
            rw [pow_succ, Module.End.mul_apply]
        _ = ((rationalChowCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
              ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT)
                (twistOver n T 1))) ^ jj)
            (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) j)
              (a - 1) (q ⊗ₜ[ℤ] ((invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)).capOnChow
                C ((projectiveSpaceOver n T ↘ T) ≫ sT) (a - 1)
                (chowGroupCast C ((projectiveSpaceOver n T ↘ T) ≫ sT)
                  (show a = a - 1 + 1 by ring) x)))) := by rw [hH1]
        _ = DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) j)
              m (q ⊗ₜ[ℤ] capPow C ((projectiveSpaceOver n T ↘ T) ≫ sT)
                (invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)) jj (a - 1) m
                (by push_cast at h; omega)
                ((invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)).capOnChow
                  C ((projectiveSpaceOver n T ↘ T) ≫ sT) (a - 1)
                  (chowGroupCast C ((projectiveSpaceOver n T ↘ T) ≫ sT)
                    (show a = a - 1 + 1 by ring) x))) :=
            ih (a - 1) m _ q _
        _ = DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C ((projectiveSpaceOver n T ↘ T) ≫ sT) j)
              m (q ⊗ₜ[ℤ] capPow C ((projectiveSpaceOver n T ↘ T) ≫ sT)
                (invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)) (jj + 1) a m h x) := by
            rw [capPow_succ_apply]
  -- homogeneous pushforward = bundleProjection component
  have hhom : ∀ (k m : ℤ) (hm : k + n = m + j) (q : ℚ) (α : chowGroup C sT k),
      rationalProperChowPushforward C ((projectiveSpaceOver n T ↘ T) ≫ sT) sT
          (f := projectiveSpaceOver n T ↘ T) rfl
        (((rationalChowCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
            ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT)
              (twistOver n T 1))) ^ j)
          (flatPull C sT (projectiveSpaceOver n T ↘ T) n (relativeDimension_projectiveSpaceOver n T)
            (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) k (q ⊗ₜ[ℤ] α)))) =
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) m
        (q ⊗ₜ[ℤ] bundleProjection C sT ((projectiveSpaceOver n T ↘ T) ≫ sT)
          (projectiveSpaceOver n T ↘ T) rfl n (relativeDimension_projectiveSpaceOver n T)
          (invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)) j k m hm α) := by
    intro k m hm q α
    rw [flatPull_of_tmul C sT (projectiveSpaceOver n T ↘ T) n
      (relativeDimension_projectiveSpaceOver n T) k q α,
      hpow j (k + n) m hm q _,
      rationalProperChowPushforward_of_tmul]
    simp only [bundleProjection, AddMonoidHom.coe_comp, Function.comp_apply, bundlePullback,
      flatPullbackChowOfRelativeDimension]
  -- conclude by DirectSum / TensorProduct induction, case split on j vs n
  show rationalProperChowPushforward C ((projectiveSpaceOver n T ↘ T) ≫ sT) sT
        (f := projectiveSpaceOver n T ↘ T) rfl
      (((rationalChowCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
          ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C ((projectiveSpaceOver n T ↘ T) ≫ sT)
            (twistOver n T 1))) ^ j)
        (flatPull C sT (projectiveSpaceOver n T ↘ T) n (relativeDimension_projectiveSpaceOver n T) β)) =
    if j = n then β else 0
  induction β using DirectSum.induction_on with
  | zero =>
    by_cases hjn : j = n <;> simp [hjn]
  | of k t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      by_cases hjn : j = n <;> simp [hjn]
    | tmul q α =>
      by_cases hjn : j = n
      · rw [if_pos hjn, hhom k k (by omega) q α]
        have hself : bundleProjection C sT ((projectiveSpaceOver n T ↘ T) ≫ sT)
              (projectiveSpaceOver n T ↘ T) rfl n (relativeDimension_projectiveSpaceOver n T)
              (invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)) j k k
              (by omega) α = α := by
          subst hjn
          exact IsProjectiveTower.bundleProjection_self C
            (FreeTower.isProjectiveTower_projectiveSpaceOver j T) sT
            ((projectiveSpaceOver j T ↘ T) ≫ sT) rfl (relativeDimension_projectiveSpaceOver j T) k α
        rw [hself]
      · rw [if_neg hjn]
        rcases lt_trichotomy j n with hlt | heq | hgt
        · rw [hhom k (k + n - j) (by ring) q α]
          have hz : bundleProjection C sT ((projectiveSpaceOver n T ↘ T) ≫ sT)
                  (projectiveSpaceOver n T ↘ T) rfl n (relativeDimension_projectiveSpaceOver n T)
                  (invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)) j k (k + n - j)
                  (by ring) α = 0 :=
              bundleProjection_eq_zero_of_lt C sT ((projectiveSpaceOver n T ↘ T) ≫ sT)
                (projectiveSpaceOver n T ↘ T) rfl n (relativeDimension_projectiveSpaceOver n T)
                (invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)) j hlt k
                (k + n - j) (by ring) α
          rw [hz]
          simp
        · exact absurd heq hjn
        · rw [hhom k (k + n - j) (by ring) q α]
          have hz : bundleProjection C sT ((projectiveSpaceOver n T ↘ T) ≫ sT)
                  (projectiveSpaceOver n T ↘ T) rfl n (relativeDimension_projectiveSpaceOver n T)
                  (invCap C ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1)) j k (k + n - j)
                  (by ring) α = 0 :=
              projectionHyperplaneAbove C (FreeTower.isProjectiveTower_projectiveSpaceOver n T) sT
                ((projectiveSpaceOver n T ↘ T) ≫ sT) rfl (relativeDimension_projectiveSpaceOver n T)
                j hgt k (k + n - j) (by ring) α
          rw [hz]
          simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]
      by_cases hjn : j = n <;> simp [hjn]
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]
    by_cases hjn : j = n <;> simp [hjn]


end HodgeAtoms.SchemeGRR
