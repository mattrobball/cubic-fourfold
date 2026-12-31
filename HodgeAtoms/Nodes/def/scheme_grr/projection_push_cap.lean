module

public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.GysinChernCharacter
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DerivedChernClasses
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectPowerSumChernCharacter

public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks Stacks.Chow
open scoped TensorProduct

universe u
namespace HodgeAtoms.SchemeGRR
attribute [local instance 10000] HasDerivedCategory.standard

/-- The projection formula for the `p`-th Chern character component of a perfect
complex along a proper morphism: `f_*(ch_p(f^*E) ∩ z) = ch_p(E) ∩ f_*z`. -/
theorem projectionPushCap (C : ChowSituation.{u}) {X Y : Scheme.{u}}
    (sY : Y ⟶ C.S) [LocallyOfFiniteType sY] (f : X ⟶ Y) [IsProper f]
    (E : DerivedCategory Y.Modules) (hE : HasDefinedChernClasses E) (p : ℕ)
    (z : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (f ≫ sY) j) :
    rationalProperChowPushforward C (f ≫ sY) sY (f := f) rfl
      (rationalChowCap C (gysinSystemOfInvertible C) (f ≫ sY) p
        (perfectChernCharacterComponent C (f ≫ sY) (hE.derivedPullback f) p) z) =
    rationalChowCap C (gysinSystemOfInvertible C) sY p
      (perfectChernCharacterComponent C sY hE p)
      (rationalProperChowPushforward C (f ≫ sY) sY (f := f) rfl z) := by
  have h1 := TotalChowClass.res_apply_eq_chowCohomologyRestrictionOfEq C (f ≫ sY) sY rfl
    (perfectPowerSum C sY hE p) p
  have h2 := congrFun (res_perfectPowerSum_derivedPullback C sY hE f rfl (hE.derivedPullback f) p) p
  have hcomp : chowCohomologyRestrictionOfEq C (f ≫ sY) sY rfl (gysinSystemOfInvertible C)
        (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) (p : ℤ)
        (perfectPowerSumComponent C sY hE p) =
      perfectPowerSumComponent C (f ≫ sY) (hE.derivedPullback f) p :=
    h1.symm.trans h2
  have hres : ((chowCohomologyRestrictionOfEq C (f ≫ sY) sY rfl (gysinSystemOfInvertible C)
          (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) (p : ℤ)).toIntLinearMap.baseChange ℚ)
        (perfectChernCharacterComponent C sY hE p) =
      perfectChernCharacterComponent C (f ≫ sY) (hE.derivedPullback f) p := by
    show ((chowCohomologyRestrictionOfEq C (f ≫ sY) sY rfl (gysinSystemOfInvertible C)
            (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) (p : ℤ)).toIntLinearMap.baseChange ℚ)
          (((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ] perfectPowerSumComponent C sY hE p) =
        ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          perfectPowerSumComponent C (f ≫ sY) (hE.derivedPullback f) p
    rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, hcomp]
  have hproj := congrArg (fun L => L z)
    (rationalProperChowPushforward_comp_rationalChowCap C (f ≫ sY) sY rfl (p : ℤ)
      (perfectChernCharacterComponent C sY hE p))
  simp only [LinearMap.comp_apply] at hproj
  rw [hres] at hproj
  exact hproj

end HodgeAtoms.SchemeGRR
