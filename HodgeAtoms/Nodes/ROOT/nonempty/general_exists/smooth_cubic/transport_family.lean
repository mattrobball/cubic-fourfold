module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.diffeomorphism

public section

open MvPolynomial
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

-- The library topology on the projectivization is the one of its charts.
attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

/-- A smooth family of maps of projective space that starts at the identity and whose member at
`a` is a diffeomorphism carrying one smooth cubic fourfold onto another gives a diffeomorphism
between the two under which the Kähler classes correspond. -/
@[blueprint "nl_transport_diffeomorph"]
theorem exists_transport_diffeomorph {J : Type*} [Fintype J]
    (P : J → MvPolynomial (Fin (5 + 1)) ℂ) (F₀ : SmoothCubicEquation) (a₀ : J → ℂ)
    (h₀ : F₀.form = ∑ j, a₀ j • P j)
    (Φ : (J → ℂ) × ℙ ℂ (Fin (5 + 1) → ℂ) → ℙ ℂ (Fin (5 + 1) → ℂ))
    (hΦ : ContMDiff (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin 5 → ℂ)) 𝓘(ℝ, Fin 5 → ℂ) ∞ Φ)
    (hΦ₀ : ∀ p, Φ (a₀, p) = p) (a : J → ℂ) (E : SmoothCubicEquation)
    (hE : E.form = ∑ j, a j • P j)
    (hΨ : ∃ Ψ : ℙ ℂ (Fin (5 + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 5 → ℂ), 𝓘(ℝ, Fin 5 → ℂ)⟯
      ℙ ℂ (Fin (5 + 1) → ℂ), ∀ p, Ψ p = Φ (a, p))
    (himg : (fun p => Φ (a, p)) '' TauCeti.complexProjectiveZeroLocus
        (fun _ : Fin 1 => ∑ j, a₀ j • P j) =
      TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => ∑ j, a j • P j)) :
    ∃ ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ E.Points,
      (∀ x, E.toProjective (ψ x) = Φ (a, F₀.toProjective x)) ∧
        F₀.realClass 2 (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 E.closedKahlerForm) =
          F₀.realClass 2 F₀.closedKahlerForm := by
  obtain ⟨Ψ, hΨ⟩ := hΨ
  have himg' : Ψ '' TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F₀.form) =
      TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => E.form) := by
    rw [h₀, hE, ← himg]
    exact Set.image_congr fun p _ => hΨ p
  obtain ⟨ψ, hψ⟩ := SmoothCubicEquation.exists_diffeomorph F₀ E Ψ himg'
  refine ⟨ψ, fun x => (hψ x).trans (hΨ _), ?_⟩
  have hc : ContMDiff (𝓡∂ 1) 𝓘(ℝ, J → ℂ) ∞
      (fun t : Set.Icc (0 : ℝ) 1 => a₀ + (t : ℝ) • (a - a₀)) :=
    (show ContDiff ℝ ∞ (fun s : ℝ => a₀ + s • (a - a₀)) by fun_prop).contMDiff.comp
      contMDiff_subtypeVal_Icc
  have hK : ContMDiff (𝓘(ℝ, Fin 4 → ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, Fin 5 → ℂ) ∞
      (fun q : F₀.Points × Set.Icc (0 : ℝ) 1 =>
        Φ (a₀ + (q.2 : ℝ) • (a - a₀), F₀.toProjective q.1)) :=
    hΦ.comp ((hc.comp contMDiff_snd).prodMk (F₀.contMDiff_toProjective.comp contMDiff_fst))
  refine SmoothCubicEquation.realClass_mpullback_kahlerForm ψ _ hK (fun x => ?_) (fun x => ?_)
  · simp [hΦ₀]
  · simpa using ((hψ x).trans (hΨ _)).symm

end HodgeAtoms
