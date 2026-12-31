module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.embedding_diffeomorph
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

-- The library topology on the projectivization is the one of its charts.
attribute [-instance] ComplexProjectiveSpace.instTopologicalSpace

namespace SmoothCubicEquation

/-- The map to projective space is a smooth embedding over the real numbers. -/
theorem isSmoothEmbedding_real_toProjective (F : SmoothCubicEquation) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) ∞ F.toProjective :=
  (F.isSmoothEmbedding_toProjective.of_le (by simp)).restrictScalars ℝ (by simp)

/-- A diffeomorphism of projective space that carries the zero locus of one smooth cubic onto the
zero locus of another restricts to a diffeomorphism of the two cubic fourfolds. -/
@[blueprint "nl_cubic_diffeomorph"]
theorem exists_diffeomorph (F₀ F : SmoothCubicEquation)
    (Ψ : ℙ ℂ (Fin (5 + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 5 → ℂ), 𝓘(ℝ, Fin 5 → ℂ)⟯ ℙ ℂ (Fin (5 + 1) → ℂ))
    (h : Ψ '' TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F₀.form) =
      TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F.form)) :
    ∃ ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points,
      ∀ x, F.toProjective (ψ x) = Ψ (F₀.toProjective x) :=
  exists_diffeomorph_of_image_range F₀.isSmoothEmbedding_real_toProjective
    F.isSmoothEmbedding_real_toProjective Ψ
    (by rw [F₀.range_toProjective, F.range_toProjective, h])

end SmoothCubicEquation

end HodgeAtoms
