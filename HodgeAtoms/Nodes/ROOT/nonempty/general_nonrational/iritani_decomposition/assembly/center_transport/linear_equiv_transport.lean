module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1

public section

open scoped DirectSum

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- The parity decomposition of a complex vector space transports along a complex linear
equivalence: the mapped submodules again decompose the target. -/
@[instance_reducible]
noncomputable def submoduleDecomposition_map {V V' : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (ε : V ≃ₗ[ℂ] V') (𝒱 : ZMod 2 → Submodule ℂ V) [DirectSum.Decomposition 𝒱] :
    DirectSum.Decomposition (fun p => (𝒱 p).map ε.toLinearMap) := by
  -- Componentwise, `ε` identifies a summand with its image.
  have hkey : DirectSum.coeLinearMap (fun p => (𝒱 p).map ε.toLinearMap) ∘ₗ
      (DirectSum.congrLinearEquiv fun p => ε.submoduleMap (𝒱 p)).toLinearMap =
        ε.toLinearMap ∘ₗ DirectSum.coeLinearMap 𝒱 := by
    apply LinearMap.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x => simp [DirectSum.congrLinearEquiv_toLinearMap]
    | add x y hx hy => simp [map_add, hx, hy]
  have hkey₂ : ε.symm.toLinearMap ∘ₗ
      DirectSum.coeLinearMap (fun p => (𝒱 p).map ε.toLinearMap) =
        DirectSum.coeLinearMap 𝒱 ∘ₗ
          (DirectSum.congrLinearEquiv fun p => (ε.submoduleMap (𝒱 p)).symm).toLinearMap := by
    apply LinearMap.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
        have this : ((ε.submoduleMap (𝒱 i)).symm x).1 = ε.symm x.1 := rfl
        simp [DirectSum.congrLinearEquiv_toLinearMap, this]
    | add x y hx hy => simp [map_add, hx, hy]
  have hcoe : ∀ x : ⨁ p : ZMod 2, ↥(𝒱 p),
      DirectSum.coeLinearMap 𝒱 x = DirectSum.coeAddMonoidHom 𝒱 x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x => simp
    | add x y hx hy => simp [map_add, hx, hy]
  have hD₁ : DirectSum.coeLinearMap 𝒱 ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro m
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
    rw [DirectSum.decomposeLinearEquiv_apply, hcoe]
    exact DirectSum.Decomposition.left_inv m
  have hD₂ : (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap ∘ₗ
      DirectSum.coeLinearMap 𝒱 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_of,
          LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
          DirectSum.decompose_coe]
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.id_apply]
  have hDC : (DirectSum.congrLinearEquiv fun p => ε.submoduleMap (𝒱 p)).toLinearMap ∘ₗ
      (DirectSum.congrLinearEquiv fun p => (ε.submoduleMap (𝒱 p)).symm).toLinearMap =
        LinearMap.id := by
    apply LinearMap.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
        simp [DirectSum.congrLinearEquiv_toLinearMap]
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.id_apply]
  refine .ofLinearMap _
    ((DirectSum.congrLinearEquiv fun p => ε.submoduleMap (𝒱 p)).toLinearMap ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap ∘ₗ ε.symm.toLinearMap) ?_ ?_
  · -- coeLinearMap _ ∘ₗ decompose = LinearMap.id
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have h1 := LinearMap.congr_fun hkey
      ((DirectSum.decomposeLinearEquiv 𝒱).toLinearMap (ε.symm.toLinearMap v))
    simp only [LinearMap.comp_apply] at h1
    have h2 := LinearMap.congr_fun hD₁ (ε.symm.toLinearMap v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
    rw [h1, h2]
    simp
  · -- decompose ∘ₗ coeLinearMap _ = LinearMap.id
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have h3 := LinearMap.congr_fun hkey₂ z
    simp only [LinearMap.comp_apply] at h3
    rw [h3]
    have h4 := LinearMap.congr_fun hD₂
      ((DirectSum.congrLinearEquiv fun p => (ε.submoduleMap (𝒱 p)).symm).toLinearMap z)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h4
    rw [h4]
    have h5 := LinearMap.congr_fun hDC z
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h5
    exact h5

end HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
