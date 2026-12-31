module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.unit_glue
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.unit_laurent
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.orbit_equivalence
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.orbit_variation

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial

namespace HodgeAtoms

universe u

/-- If g is constant on units at each field point, then g has a unique fixed unit on B. -/
theorem existsUnique_fixedUnit_of_field_constancy
    {B : Scheme.{u}}
    (g : ∀ (U : Scheme.{u}), (U ⟶ B) → Γ(U, ⊤)ˣ → Γ(U, ⊤)ˣ)
    (nat : ∀ {U V : Scheme.{u}} (f : V ⟶ U) (b : U ⟶ B) (t : Γ(U, ⊤)ˣ),
      g V (f ≫ b) (Units.map f.appTop.hom.toMonoidHom t) =
        Units.map f.appTop.hom.toMonoidHom (g U b t))
    (field : ∀ (K : Type u) [Field K] (b : Spec (CommRingCat.of K) ⟶ B)
      (t : Γ(Spec (CommRingCat.of K), ⊤)ˣ),
      g _ b t = g _ b 1) :
    ∃! t : Γ(B, ⊤)ˣ, g B (𝟙 B) t = t := by
  apply existsUnique_fixedUnit_of_affine_tests g nat
  intro U hU b
  apply existsUnique_fixedUnit_of_nilpotent_variation
  intro v
  obtain ⟨p, hp, hk⟩ := unitOrbit_laurent_on_spec g nat field U b v
  refine ⟨p - C (g U b v : Γ(U, ⊤)), isNilpotent_laurent_of_field_evaluations p _ hk, fun t => ?_⟩
  rw [map_sub, eval₂_C, RingHom.id_apply, hp]

end HodgeAtoms
