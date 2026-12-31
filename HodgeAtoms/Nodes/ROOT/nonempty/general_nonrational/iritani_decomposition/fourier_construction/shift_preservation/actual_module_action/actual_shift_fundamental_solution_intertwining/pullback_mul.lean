module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ

/-- Base-changing the rational ordinary-cohomology pullback to the homogeneous-parameter
localization preserves multiplication on the base-changed tensor product. -/
theorem ordinaryCohomologyPullback_baseChange_mul {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y))
    (x y : A ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) :
    ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) (x * y) =
      ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) x *
        ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) y := by
  have : LeftDistribClass (A ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) :=
    (inferInstance : Distrib (A ⊗[ℚ] OrdinaryCohomologyRing Y ℚ)).toLeftDistribClass
  have : RightDistribClass (A ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) :=
    (inferInstance : Distrib (A ⊗[ℚ] OrdinaryCohomologyRing Y ℚ)).toRightDistribClass
  have : LeftDistribClass (A ⊗[ℚ] OrdinaryCohomologyRing X ℚ) :=
    (inferInstance : Distrib (A ⊗[ℚ] OrdinaryCohomologyRing X ℚ)).toLeftDistribClass
  have : RightDistribClass (A ⊗[ℚ] OrdinaryCohomologyRing X ℚ) :=
    (inferInstance : Distrib (A ⊗[ℚ] OrdinaryCohomologyRing X ℚ)).toRightDistribClass
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
      induction y using TensorProduct.inductionOn with
      | tmul b n =>
          calc
            ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                ((a ⊗ₜ[ℚ] m) * (b ⊗ₜ[ℚ] n))
              = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  ((a * b) ⊗ₜ[ℚ] (m * n)) := by
                    rw [Algebra.TensorProduct.tmul_mul_tmul]
            _ = (a * b) ⊗ₜ[ℚ]
                  ((ordinaryCohomologyPullback ℚ f).toLinearMap (m * n)) := by
                    rw [LinearMap.baseChange_tmul]
            _ = (a * b) ⊗ₜ[ℚ]
                  ((ordinaryCohomologyPullback ℚ f).toLinearMap m *
                    (ordinaryCohomologyPullback ℚ f).toLinearMap n) := by
                    rw [show (ordinaryCohomologyPullback ℚ f).toLinearMap (m * n) =
                        (ordinaryCohomologyPullback ℚ f).toLinearMap m *
                          (ordinaryCohomologyPullback ℚ f).toLinearMap n from
                        (ordinaryCohomologyPullback ℚ f).map_mul m n]
            _ = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  (a ⊗ₜ[ℚ] m) *
                ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  (b ⊗ₜ[ℚ] n) := by
                    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
                      Algebra.TensorProduct.tmul_mul_tmul]
      | add y₁ y₂ hy₁ hy₂ =>
          calc
            ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                ((a ⊗ₜ[ℚ] m) * (y₁ + y₂))
              = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  ((a ⊗ₜ[ℚ] m) * y₁ + (a ⊗ₜ[ℚ] m) * y₂) := by
                    rw [mul_add]
            _ = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  ((a ⊗ₜ[ℚ] m) * y₁) +
                ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  ((a ⊗ₜ[ℚ] m) * y₂) := by
                    rw [map_add]
            _ = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  (a ⊗ₜ[ℚ] m) *
                ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) y₁ +
                ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  (a ⊗ₜ[ℚ] m) *
                ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) y₂ := by
                    rw [hy₁, hy₂]
            _ = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  (a ⊗ₜ[ℚ] m) *
                (((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) y₁ +
                  ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) y₂) := by
                    rw [mul_add]
            _ = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  (a ⊗ₜ[ℚ] m) *
                ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                  (y₁ + y₂) := by
                    rw [map_add]
  | add x₁ x₂ hx₁ hx₂ =>
      calc
        ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
            ((x₁ + x₂) * y)
          = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
              (x₁ * y + x₂ * y) := by
                rw [add_mul]
        _ = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) (x₁ * y) +
              ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
                (x₂ * y) := by
                rw [map_add]
        _ = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) x₁ *
              ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) y +
            ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) x₂ *
              ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) y := by
                rw [hx₁, hx₂]
        _ = (((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) x₁ +
              ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) x₂) *
              ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) y := by
                rw [add_mul]
        _ = ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A)
              (x₁ + x₂) *
              ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) y := by
                rw [map_add]

end HodgeAtoms
