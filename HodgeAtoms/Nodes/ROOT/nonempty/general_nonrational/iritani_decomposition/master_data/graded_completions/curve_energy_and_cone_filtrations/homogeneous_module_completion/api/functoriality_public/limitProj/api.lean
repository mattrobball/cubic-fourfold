module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj

public noncomputable section

open CategoryTheory
open scoped DirectSum

universe u

namespace HodgeAtoms.NativeFilteredGradedModuleCompletion

variable {C K : Type u} [Ring C] [AddCommGroup K] [Module C K]
  (G : ℤ → Submodule C K) (F : ℕ → Submodule C K) (hF : Antitone F)

/-- The truncation of an element of the completion is the limit projection of its degree-`w`
component. -/
@[blueprint "HodgeAtoms.NativeFilteredGradedModuleCompletion.proj_eq_limit_π"]
theorem proj_eq_limit_π (w : ℤ) (n : ℕ) (x : completion G F hF) :
    proj G F hF w n x =
      (Limits.limit.π (tower G F hF w) (Opposite.op n)).hom
        ((equiv G F hF x) w) := by
  simp only [proj, limitProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.component.of]
  rfl

/-- Projections of the completed homogeneous component are compatible under the quotient maps. -/
@[blueprint "HodgeAtoms.NativeFilteredGradedModuleCompletion.proj_factor"]
theorem proj_factor (w : ℤ) (m n : ℕ) (h : n ≤ m) (x : completion G F hF) :
    Submodule.factor (Submodule.comap_mono (f := (G w).subtype) (hF h))
      (proj G F hF w m x) = proj G F hF w n x := by
  change Submodule.factor (Submodule.comap_mono (f := (G w).subtype) (hF h))
      (limitProj G F hF w m ((equiv G F hF x) w)) =
    limitProj G F hF w n ((equiv G F hF x) w)
  exact limit_factor G F hF w m n h ((equiv G F hF x) w)

/-- A linear map out of the direct sum of the limits, applied to an element of the completion,
only sees the element through the identification of the completion with that direct sum. -/
@[blueprint "HodgeAtoms.NativeFilteredGradedModuleCompletion.toModule_equiv"]
theorem toModule_equiv {N : Type u} [AddCommGroup N] [Module C N]
    (g : ∀ w : ℤ, ↥(Limits.limit (tower G F hF w)) →ₗ[C] N) (x : completion G F hF) :
    DirectSum.toModule C ℤ N g (equiv G F hF x) = DirectSum.toModule C ℤ N g x := by
  simp only [equiv]
  rfl

/-- On a homogeneous input, summing linear evaluations of level-`n` truncations
amounts to evaluating the single truncation in its degree. -/
theorem toModule_limitProj_of_mem_piece {N : Type u} [AddCommGroup N] [Module C N]
    (n : ℕ) (g : ∀ w : ℤ, (G w ⧸ (F n).comap (G w).subtype) →ₗ[C] N)
    (w : ℤ) (x : completion G F hF) (hx : x ∈ piece G F hF w) :
    DirectSum.toModule C ℤ N (fun v => g v ∘ₗ limitProj G F hF v n)
      (equiv G F hF x) = g w (proj G F hF w n x) := by
  obtain ⟨a, ha⟩ : ∃ a, DirectSum.lof C ℤ (fun v => ↥(Limits.limit (tower G F hF v))) w a =
      equiv G F hF x := DirectSum.mem_summand.1 hx
  simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← ha,
    DirectSum.toModule_lof, DirectSum.component.of, dite_true]

variable {C K₁ K₂ K₃ : Type u} [CommRing C]
  [AddCommGroup K₁] [Module C K₁] [AddCommGroup K₂] [Module C K₂]
  [AddCommGroup K₃] [Module C K₃]
  (G₁ : ℤ → Submodule C K₁) (F₁ : ℕ → Submodule C K₁)
  (G₂ : ℤ → Submodule C K₂) (F₂ : ℕ → Submodule C K₂)
  (G₃ : ℤ → Submodule C K₃) (F₃ : ℕ → Submodule C K₃)

/-- The bilinear map on quotients evaluates on representatives. -/
theorem quotientBilinear_mk
    (β : K₁ →ₗ[C] K₂ →ₗ[C] K₃) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G₁ u → y ∈ G₂ v → β x y ∈ G₃ (u + v + c))
    (h₁ : ∀ n x y, x ∈ F₁ n → β x y ∈ F₃ n)
    (h₂ : ∀ n x y, y ∈ F₂ n → β x y ∈ F₃ n)
    (u v : ℤ) (n : ℕ) (x : G₁ u) (y : G₂ v) :
    quotientBilinear G₁ F₁ G₂ F₂ G₃ F₃ β c hG h₁ h₂ u v n
      (((F₁ n).comap (G₁ u).subtype).mkQ x)
      (((F₂ n).comap (G₂ v).subtype).mkQ y) =
    ((F₃ n).comap (G₃ (u+v+c)).subtype).mkQ ⟨β x y, hG u v x y x.property y.property⟩ := by
  rfl

end HodgeAtoms.NativeFilteredGradedModuleCompletion
