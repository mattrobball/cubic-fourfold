module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import Hironaka.Algebra.Derivative.Extension

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {A L Q T : Type u} [CommRing A] [CommRing L] [CommRing Q] [CommRing T]
  [Algebra A L] [Algebra L Q] [Algebra A Q] [IsScalarTower A L Q]
  [Algebra Q T] [Algebra A T] [Algebra L T]
  [IsScalarTower A Q T] [IsScalarTower A L T] [IsScalarTower L Q T]

omit [Algebra A T] [IsScalarTower A Q T] [IsScalarTower A L T] in
/-- The base-change lift of the Kähler differential map `Ω[L⁄A] → T ⊗[Q] Ω[Q⁄A]`
sends a pure tensor `t ⊗ w` to `t ⊗ (dw mapped to the second stage)`. -/
theorem towerTensorDifferentialsLift_tmul (t : T) (w : Ω[L⁄A]) :
    ((TensorProduct.isBaseChange L Ω[L⁄A] T).lift
      (((TensorProduct.mk Q T Ω[Q⁄A] 1).restrictScalars L).comp
        (KaehlerDifferential.map A A L Q))) (t ⊗ₜ[L] w) =
      t ⊗ₜ[Q] (KaehlerDifferential.map A A L Q w) := by
  have h1 : (t ⊗ₜ[L] w) = t • ((TensorProduct.mk L T Ω[L⁄A] 1) w) := by
    simp [TensorProduct.smul_tmul']
  rw [h1, map_smul, (TensorProduct.isBaseChange L Ω[L⁄A] T).lift_eq]
  simp [TensorProduct.smul_tmul', TensorProduct.mk_apply]

omit [Algebra A T] [IsScalarTower A Q T] [IsScalarTower A L T] in
/-- For a tower `A → L → Q → T` with `Q` formally smooth over `L`, the map
`T ⊗[L] Ω[L⁄A] → T ⊗[Q] Ω[Q⁄A]` induced by the Kähler differential map is injective:
the base-change map `Q ⊗[L] Ω[L⁄A] → Ω[Q⁄A]` is split injective, and tensoring a split
injection with `T` over `Q` keeps it injective. -/
@[blueprint "tower_tensor_differentials_injective"]
theorem towerTensorDifferentials_injective [Algebra.FormallySmooth L Q] :
    Function.Injective
      ((TensorProduct.isBaseChange L Ω[L⁄A] T).lift
        (((TensorProduct.mk Q T Ω[Q⁄A] 1).restrictScalars L).comp
          (KaehlerDifferential.map A A L Q))) := by
  obtain ⟨r, hr⟩ : ∃ r : Ω[Q⁄A] →ₗ[Q] (Q ⊗[L] Ω[L⁄A]),
      r ∘ₗ KaehlerDifferential.mapBaseChange A L Q = LinearMap.id :=
    Derivation.exists_retraction_mapBaseChange
  -- The `Q`-linear map `Q ⊗[L] Ω[L⁄A] → T ⊗[L] Ω[L⁄A]` induced by `1 ⊗ ·`.
  set ΨQ : (Q ⊗[L] Ω[L⁄A]) →ₗ[Q] (T ⊗[L] Ω[L⁄A]) :=
    (TensorProduct.isBaseChange L Ω[L⁄A] Q).lift (TensorProduct.mk L T Ω[L⁄A] 1) with hΨQ
  have hΨQ_tmul : ∀ (q : Q) (w : Ω[L⁄A]),
      ΨQ (q ⊗ₜ[L] w) = (Algebra.algebraMap Q T q) ⊗ₜ[L] w := by
    intro q w
    have h1 : (q ⊗ₜ[L] w) = q • ((TensorProduct.mk L Q Ω[L⁄A] 1) w) := by
      simp [TensorProduct.smul_tmul']
    rw [hΨQ, h1, map_smul, (TensorProduct.isBaseChange L Ω[L⁄A] Q).lift_eq]
    simp [TensorProduct.smul_tmul', TensorProduct.mk_apply, Algebra.algebraMap_eq_smul_one]
  -- The retraction, base-changed to `T`.
  set Ψ : (T ⊗[Q] Ω[Q⁄A]) →ₗ[T] (T ⊗[L] Ω[L⁄A]) :=
    (TensorProduct.isBaseChange Q Ω[Q⁄A] T).lift (ΨQ.comp r) with hΨ
  set Φ : (T ⊗[L] Ω[L⁄A]) →ₗ[T] (T ⊗[Q] Ω[Q⁄A]) :=
    (TensorProduct.isBaseChange L Ω[L⁄A] T).lift
      (((TensorProduct.mk Q T Ω[Q⁄A] 1).restrictScalars L).comp
        (KaehlerDifferential.map A A L Q)) with hΦ
  have hΨ_tmul : ∀ (t : T) (z : Ω[Q⁄A]), Ψ (t ⊗ₜ[Q] z) = t • (ΨQ (r z)) := by
    intro t z
    have h1 : (t ⊗ₜ[Q] z) = t • ((TensorProduct.mk Q T Ω[Q⁄A] 1) z) := by
      simp [TensorProduct.smul_tmul']
    rw [hΨ, h1, map_smul, (TensorProduct.isBaseChange Q Ω[Q⁄A] T).lift_eq]
    rfl
  have hcomp : ∀ (x : T ⊗[L] Ω[L⁄A]), Ψ (Φ x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul t w =>
      have hΦtw : Φ (t ⊗ₜ[L] w) =
          t ⊗ₜ[Q] (KaehlerDifferential.map A A L Q w) := by
        rw [hΦ]; exact towerTensorDifferentialsLift_tmul t w
      rw [hΦtw, hΨ_tmul]
      have h1 : r (KaehlerDifferential.map A A L Q w) = (1 : Q) ⊗ₜ[L] w := by
        have h := LinearMap.congr_fun hr ((1 : Q) ⊗ₜ[L] w)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
        rw [KaehlerDifferential.mapBaseChange_tmul] at h
        simpa using h
      rw [h1, hΨQ_tmul]
      simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp [hx, hy]
  intro x y hxy
  have h := congrArg Ψ hxy
  rwa [hcomp x, hcomp y] at h

end HodgeAtoms.Stack

end
