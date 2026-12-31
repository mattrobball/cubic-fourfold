module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistFormula
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.GysinChernCharacter
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterMultiplicative
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow

public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks Stacks.Chow
open scoped TensorProduct
universe u
namespace HodgeAtoms.SchemeGRR

theorem projectionFirstChernPowerCap (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] :
    ∀ (m : ℕ) (r : ℚ) (L : X.Modules)
      [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj
        X.ringCatSheaf.property L],
      rationalChowCap C (gysinSystemOfInvertible C) sX m
        (r ⊗ₜ[ℤ] (TotalChowClass.firstChernTotal C sX L ^ m) m) =
      r • (rationalChowCap C (gysinSystemOfInvertible C) sX 1
        ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C
          sX L)) ^ m := by
    intro m
    induction m with
    | zero =>
      intro r L _
      have h0 : (r ⊗ₜ[ℤ]
            (TotalChowClass.firstChernTotal C sX L ^ 0) 0) =
          r • ((1 : ℚ) ⊗ₜ[ℤ] (1 : TotalChowClass C sX) 0) := by
        rw [pow_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h0, map_smul, Stacks.WeilDeRham.rationalChowCap_one_zero, pow_zero]
    | succ m ih =>
      intro r L _
      have h1comp : (1 : ℚ) ⊗ₜ[ℤ]
            TotalChowClass.firstChernTotal C sX L 1 =
          (1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C
            sX L := by
        rw [TotalChowClass.firstChernTotal_apply_one]
        congr 1
      have hsum := rationalChowCap_tmul_mul_apply C sX
        (TotalChowClass.firstChernTotal C sX L ^ m)
        (TotalChowClass.firstChernTotal C sX L) r 1 (m + 1)
      simp only [mul_one] at hsum
      rw [pow_succ, hsum]
      refine (Finset.sum_eq_single_of_mem (1 : ℕ) (Finset.mem_range.mpr (by omega)) ?_).trans ?_
      · intro k _ hk
        rw [TotalChowClass.firstChernTotal_apply_of_ne C _ L hk,
          TensorProduct.tmul_zero, map_zero, mul_zero]
      · have hm1 : m + 1 - 1 = m := by omega
        rw [hm1, h1comp, ih r L, pow_succ, smul_mul_assoc]
        rfl

end HodgeAtoms.SchemeGRR
