module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.class_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_square_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.transport

public section

open CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms.SmoothCubicEquation

variable {F₀ E : SmoothCubicEquation}
  (ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ E.Points)

/-- Pullback along the inverse of a diffeomorphism followed by pullback along the diffeomorphism is the
identity. -/
theorem mpullback_mpullback_symm (k : ℕ) (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F₀.Points k) :
    TauCeti.closedForms.mpullback ψ ψ.contMDiff k
      (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff k b) = b := by
  refine Subtype.ext ?_
  rw [TauCeti.closedForms.coe_mpullback, TauCeti.closedForms.coe_mpullback]
  refine (SmoothForm.mpullback_mpullback ψ ψ.symm ψ.contMDiff ψ.symm.contMDiff b.1).trans ?_
  refine (SmoothForm.mpullback_congr _ contMDiff_id (funext fun x => ψ.symm_apply_apply x) b.1).trans ?_
  exact LinearMap.congr_fun SmoothForm.mpullback_id b.1

/-- For a linear family of closed real four-forms on a smooth cubic fourfold and a diffeomorphism onto
another one, the parameters whose form is carried to a class of type `(2,2)` form a subspace. -/
theorem exists_type_submodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    (β : V →ₗ[ℝ] TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F₀.Points 4) :
    ∃ T : Submodule ℝ V, ∀ v, v ∈ T ↔
      E.complexClass (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 (β v)) ∈
        (deRhamClass (E := Fin 4 → ℂ) E.Points).2 2 2 := by
  let c (v : V) := E.complexClass (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 (β v))
  have hs (r : ℝ) (v : V) : c (r • v) = (r : ℂ) • c v := by
    simp only [c, map_smul, E.complexClass_smul]
  refine ⟨{ carrier := {v | c v ∈ (deRhamClass (E := Fin 4 → ℂ) E.Points).2 2 2}
            add_mem' := fun {v w} hv hw => ?_
            zero_mem' := ?_
            smul_mem' := fun r v hv => ?_ }, fun v => Iff.rfl⟩
  · have h : c (v + w) = c v + c w := by simp only [c, map_add, E.complexClass_add]
    exact (congrArg (· ∈ (deRhamClass (E := Fin 4 → ℂ) E.Points).2 2 2) h).mpr
      (Submodule.add_mem _ hv hw)
  · have h : c 0 = 0 := by simpa using hs 0 0
    exact (congrArg (· ∈ (deRhamClass (E := Fin 4 → ℂ) E.Points).2 2 2) h).mpr
      (Submodule.zero_mem _)
  · exact (congrArg (· ∈ (deRhamClass (E := Fin 4 → ℂ) E.Points).2 2 2) (hs r v)).mpr
      (Submodule.smul_mem _ _ hv)

variable (hψ : F₀.realClass 2 (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 E.closedKahlerForm) =
      F₀.realClass 2 F₀.closedKahlerForm)
include hψ

/-- A diffeomorphism that preserves the class of the Kähler form carries the class of its square to a
class of type `(2,2)`. -/
theorem complexClass_transport_kahlerSquare_mem
    (h : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F₀.Points 4)
    (hh : F₀.realClass 4 h = F₀.realClass 4 F₀.kahlerSquare) :
    E.complexClass (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 h) ∈
      (deRhamClass (E := Fin 4 → ℂ) E.Points).2 2 2 := by
  have h1 : E.realClass 4 (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 h) =
      E.realClass 4 E.kahlerSquare := by
    refine realClass_eq_of_mpullback ψ ?_
    rw [mpullback_mpullback_symm, realClass_mpullback_kahlerSquare ψ hψ, hh]
  have h2 := E.complexClass_kahlerSquare_mem
  rw [E.complexClass_eq_coefficientMap] at h2 ⊢
  rwa [h1]

/-- **Positivity after transport.** If a diffeomorphism that preserves the class of the Kähler form
carries the class of `b` to a class of type `(2,2)`, and `b` is orthogonal to the square of the Kähler
form and has a nonzero class, then the integral of the square of `b` is positive. -/
@[blueprint "nl_transport_pairing_pos"]
theorem pairing_self_pos_of_transport
    (b h : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F₀.Points 4)
    (hh : F₀.realClass 4 h = F₀.realClass 4 F₀.kahlerSquare)
    (hb : E.complexClass (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 b) ∈
      (deRhamClass (E := Fin 4 → ℂ) E.Points).2 2 2)
    (h0 : F₀.pairing b h = 0) (hne : F₀.realClass 4 b ≠ 0) : 0 < F₀.pairing b b := by
  let c := TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 b
  have hc : TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 c = b := mpullback_mpullback_symm ψ 4 b
  have h1 : F₀.pairing b b = E.pairing c c := by
    rw [← pairing_mpullback ψ hψ c c, hc]
  rw [h1]
  refine E.pairing_self_pos c hb ?_ fun hz => hne ?_
  · rw [← pairing_mpullback ψ hψ c E.kahlerSquare, hc]
    exact (F₀.pairing_congr rfl ((realClass_mpullback_kahlerSquare ψ hψ).trans hh.symm)).trans h0
  · rw [← hc, realClass_mpullback, hz, map_zero]

end HodgeAtoms.SmoothCubicEquation
