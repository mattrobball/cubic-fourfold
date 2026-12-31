module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.AffineSpace.Line
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The graph of evaluation at any coefficient defines a Cartier divisor. -/
theorem evalSection_cartier {A : Type u} [CommRing A] (a : A) :
    let σ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))
    IsClosedImmersion σ ∧ σ.ker.IsEffectiveCartier := by
  let σ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))
  let d := Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))
  have sec : σ ≫ d = 𝟙 _ := by
    have hc : (Polynomial.evalRingHom a).comp (algebraMap A (Polynomial A)) = RingHom.id A :=
      RingHom.ext fun _ ↦ Polynomial.eval_C
    dsimp only [σ, d]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_id, Spec.map_id]
  exact ⟨σ.isClosedImmersion_of_comp_eq_id sec,
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := d) σ sec).isEffectiveCartier⟩

end HodgeAtoms.Stack
