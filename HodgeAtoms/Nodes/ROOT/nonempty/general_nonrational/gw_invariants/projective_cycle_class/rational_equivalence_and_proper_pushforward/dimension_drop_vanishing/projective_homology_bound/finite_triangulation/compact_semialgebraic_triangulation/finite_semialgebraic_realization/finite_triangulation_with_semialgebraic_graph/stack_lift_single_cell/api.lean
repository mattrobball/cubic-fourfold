module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
import all TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear

public section

namespace HodgeAtoms

/-- A family of affine sections is totally ordered on vertices when, for every face
and every two sections over it, one lies below the other at every vertex. -/
theorem isTotalOnVertices_of_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Finset E × (E →ᴬ[ℝ] ℝ))}
    (h : ∀ s a b, (s, a) ∈ S → (s, b) ∈ S →
      (∀ x ∈ s, a x ≤ b x) ∨ ∀ x ∈ s, b x ≤ a x) :
    TauCeti.IsTotalOnVertices S :=
  h

end HodgeAtoms
