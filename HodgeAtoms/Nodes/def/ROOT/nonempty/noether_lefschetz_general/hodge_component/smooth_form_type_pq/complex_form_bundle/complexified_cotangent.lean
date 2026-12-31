module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The complexified cotangent space

For a finite-dimensional real normed space `V`, the space `V →L[ℝ] ℂ` of continuous real-linear
maps to `ℂ` (with pointwise addition and complex scalar multiplication) is the complexification
`ℂ ⊗[ℝ] (V →L[ℝ] ℝ)` of the continuous real dual, and has complex dimension `finrank ℝ V`.
-/

@[expose] public section

open scoped TensorProduct

universe u

/-- The complexification of the continuous real dual of a finite-dimensional real normed space `V`.

The definition returns the `ℂ`-linear isomorphism `ℂ ⊗[ℝ] (V →L[ℝ] ℝ) ≃ₗ[ℂ] (V →L[ℝ] ℂ)`
characterised by `z ⊗ λ ↦ (v ↦ z * λ v)` (with `λ v` included in `ℂ`), together with the facts that
`V →L[ℝ] ℂ` is finite-dimensional over `ℂ` and has complex dimension `finrank ℝ V`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.complexified_cotangent"]
noncomputable def HodgeAtoms.complexifiedCotangent
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    { e : ℂ ⊗[ℝ] (V →L[ℝ] ℝ) ≃ₗ[ℂ] (V →L[ℝ] ℂ) //
      (∀ (z : ℂ) (l : V →L[ℝ] ℝ) (v : V), e (z ⊗ₜ[ℝ] l) v = z * (l v : ℂ)) ∧
      FiniteDimensional ℂ (V →L[ℝ] ℂ) ∧
      Module.finrank ℂ (V →L[ℝ] ℂ) = Module.finrank ℝ V } := by
  -- continuous real linear functionals are the algebraic dual
  let c1 : (V →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ V := LinearMap.toContinuousLinearMap.symm
  -- base change of the dual is the dual of the base change
  let c3 : ℂ ⊗[ℝ] Module.Dual ℝ V ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℝ] V) :=
    (TensorProduct.isBaseChange ℝ V ℂ).toDualBaseChange
  -- complex linear functionals on the base change are real linear maps to `ℂ`
  let c4 : Module.Dual ℂ (ℂ ⊗[ℝ] V) ≃ₗ[ℂ] (V →ₗ[ℝ] ℂ) :=
    (LinearMap.liftBaseChangeEquiv (R := ℝ) ℂ (M := V) (N := ℂ)).symm
  have hbij : Function.Bijective (ContinuousLinearMap.coeLM (R := ℝ) (M := V) (N₃ := ℂ) ℂ) :=
    ⟨fun f g h => ContinuousLinearMap.coe_injective h,
      fun f => ⟨LinearMap.toContinuousLinearMap f, rfl⟩⟩
  let c5 : (V →ₗ[ℝ] ℂ) ≃ₗ[ℂ] (V →L[ℝ] ℂ) := (LinearEquiv.ofBijective _ hbij).symm
  let e : ℂ ⊗[ℝ] (V →L[ℝ] ℝ) ≃ₗ[ℂ] (V →L[ℝ] ℂ) :=
    ((LinearEquiv.baseChange ℝ ℂ _ _ c1).trans c3).trans (c4.trans c5)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro z l v
    have h := (TensorProduct.isBaseChange ℝ V ℂ).toDualBaseChange_tmul z (c1 l) v
    have h5 : ∀ (g : V →ₗ[ℝ] ℂ) (w : V), c5 g w = g w := fun g w =>
      LinearMap.congr_fun
        ((LinearEquiv.ofBijective (ContinuousLinearMap.coeLM ℂ) hbij).apply_symm_apply g) w
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
    rw [h5]
    exact h
  · have : Module.Finite ℝ (V →L[ℝ] ℝ) := Module.Finite.equiv c1.symm
    have : Module.Finite ℂ (ℂ ⊗[ℝ] (V →L[ℝ] ℝ)) := inferInstance
    exact Module.Finite.equiv e
  · have : Module.Finite ℝ (V →L[ℝ] ℝ) := Module.Finite.equiv c1.symm
    rw [← e.finrank_eq, Module.finrank_baseChange, c1.finrank_eq, Subspace.dual_finrank_eq]
