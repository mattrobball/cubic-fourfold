module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.embedding
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.restricted_form

public section

open TauCeti Projectivization
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms.SmoothCubicEquation

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

variable {F : SmoothCubicEquation}

/-- The four-form `S` on the cubic fourfold has the values `θ` on the cone: at a point `p` with a
lift `x`, on tangent vectors `u j` with lifts `v j`, the value of `S` is `θ x v`. -/
@[blueprint "nl_has_cone_value"]
def HasConeValue (S : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4)
    (θ : (Fin (5 + 1) → ℂ) → (Fin 4 → Fin (5 + 1) → ℂ) → ℂ) : Prop :=
  ∀ (x : puncturedSpace (Fin (5 + 1) → ℂ)) (p : F.Points) (v : Fin 4 → Fin (5 + 1) → ℂ)
    (u : Fin 4 → Fin 4 → ℂ), mkNonzero ℂ 5 x = F.toProjective p →
    (∀ j, mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) x (v j) =
      mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p (u j)) →
    S.val p u = θ x v

/-- The condition that a four-form has given values on the cone, written out. -/
theorem hasConeValue_iff (S : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4)
    (θ : (Fin (5 + 1) → ℂ) → (Fin 4 → Fin (5 + 1) → ℂ) → ℂ) :
    HasConeValue S θ ↔ ∀ (x : puncturedSpace (Fin (5 + 1) → ℂ)) (p : F.Points)
      (v : Fin 4 → Fin (5 + 1) → ℂ) (u : Fin 4 → Fin 4 → ℂ), mkNonzero ℂ 5 x = F.toProjective p →
      (∀ j, mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) x (v j) =
        mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p (u j)) →
      S.val p u = θ x v := by
  rw [HasConeValue]

/-- A four-form is determined by its values on the cone. -/
theorem HasConeValue.eq {S S' : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4}
    {θ θ' : (Fin (5 + 1) → ℂ) → (Fin 4 → Fin (5 + 1) → ℂ) → ℂ} (h : HasConeValue S θ)
    (h' : HasConeValue S' θ') (hθ : ∀ x : puncturedSpace (Fin (5 + 1) → ℂ), ∀ v, θ x v = θ' x v) :
    S = S' := by
  refine Subtype.ext (funext fun p => ?_)
  refine ContinuousAlternatingMap.ext (f := (S.val p : (Fin 4 → ℂ) [⋀^Fin 4]→L[ℝ] ℂ))
    (g := S'.val p) fun u => ?_
  obtain ⟨x, hx⟩ := surjective_mkNonzero ℂ 5 (F.toProjective p)
  choose v hv using fun j => surjective_mfderiv_mkNonzero x
    (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p (u j))
  exact ((h x p v u hx hv).trans (hθ x v)).trans (h' x p v u hx hv).symm

/-- The values on the cone of a complex linear combination of two four-forms. -/
theorem HasConeValue.add_smul {S S' : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4}
    {θ θ' : (Fin (5 + 1) → ℂ) → (Fin 4 → Fin (5 + 1) → ℂ) → ℂ} (h : HasConeValue S θ)
    (h' : HasConeValue S' θ') (c c' : ℂ) :
    HasConeValue (c • S + c' • S') fun x v => c * θ x v + c' * θ' x v := by
  intro x p v u hx hv
  refine Eq.trans (b := c * (S.val p u : ℂ) + c' * (S'.val p u : ℂ)) rfl ?_
  exact congrArg₂ (· + ·) (congrArg (c * ·) (h x p v u hx hv)) (congrArg (c' * ·) (h' x p v u hx hv))

end HodgeAtoms.SmoothCubicEquation
