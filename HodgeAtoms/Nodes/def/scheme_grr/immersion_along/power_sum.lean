module

public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import StacksFrontier.AlgebraicGeometry.Chow.ChangeBaseScheme.GenuineChernClasses
import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.ModificationComparison

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u
namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- Test a pushforward description of the integral power sum on one rational cycle.
The cycle need not meet the support properly. -/
theorem powerSumPushforwardCap (C : ChowSituation.{u}) {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsProper i] (g : V ⟶ X) [LocallyOfFiniteType g]
    {E : DerivedCategory X.Modules} (hE : HasDefinedChernClasses E) (p : ℕ)
    (c : BivariantClass C (gysinSystemOfInvertible C) (i ≫ sX) sX i rfl p)
    (hc : properPushforwardChowCohomology C sX (i ≫ sX) i rfl c =
      perfectPowerSumComponent C sX hE p)
    (k : ℤ) (q : ℚ) (α : chowGroup C (g ≫ sX) k) :
    rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
      (perfectChernCharacterComponent C (g ≫ sX) (hE.derivedPullback g) p)
      (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (g ≫ sX) j) k (q ⊗ₜ α)) =
    rationalProperChowPushforward C (pullback.fst i g ≫ i ≫ sX) (g ≫ sX)
      (f := pullback.snd i g) (by rw [← Category.assoc, ← pullback.condition, Category.assoc])
      (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (pullback.fst i g ≫ i ≫ sX) j)
        (k - p) (((p.factorial : ℚ)⁻¹ * q) ⊗ₜ c.cap g k α)) := by
  refine (rationalChowCap_of_tmul C (gysinSystemOfInvertible C) (g ≫ sX) p
    (p.factorial : ℚ)⁻¹ (perfectPowerSumComponent C (g ≫ sX) (hE.derivedPullback g) p)
    k q α).trans ?_
  rw [rationalProperChowPushforward_of_tmul]
  have hα := chowGroupCongr_heq C (Category.id_comp (g ≫ sX)).symm k α
  have hβ := chowGroupCongr_heq C (congrArg (· ≫ sX) (Category.id_comp g)).symm k α
  have hr := TotalChowClass.idRule_res_apply_heq g (sY := sX) rfl (perfectPowerSum C sX hE p)
    p (𝟙 V) k _ _ (hα.trans hβ.symm)
  rw [res_perfectPowerSum_derivedPullback C sX hE g rfl (hE.derivedPullback g) p] at hr
  have hs := BivariantClass.idRule_heq_congr (perfectPowerSumComponent C sX hE p)
    (Category.id_comp g) k _ _ hβ
  have ht := eq_of_heq ((chowCohomologyCap_heq_idRule C (g ≫ sX)
    (perfectPowerSumComponent C (g ≫ sX) (hE.derivedPullback g) p) k α).trans (hr.trans hs))
  rw [ht, ← hc, idRule_properPushforwardChowCohomology]

end HodgeAtoms.SchemeGRR
