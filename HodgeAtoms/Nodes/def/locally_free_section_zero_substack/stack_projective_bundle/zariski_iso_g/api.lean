module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_iso_g
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_iso_g

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- The underlying algebraic-space morphism of `(zariskiIsoG T W).hom` is the identity. -/
theorem zariskiIsoG_hom_φ (T : Scheme.{u}) (W : T.Opens) :
    EtaleSiteHom.φ (zariskiIsoG T W).hom = 𝟙 _ := by
  rfl

/-- The underlying algebraic-space morphism of `(zariskiIsoG T W).inv` is the identity. -/
theorem zariskiIsoG_inv_φ (T : Scheme.{u}) (W : T.Opens) :
    EtaleSiteHom.φ (zariskiIsoG T W).inv = 𝟙 _ := by
  rfl

open TauCeti.AlgebraicGeometry.Spaces in
/-- The underlying algebraic-space morphism of `(zariskiIsoG T W).inv` is heterogeneously equal
to the identity of the algebraic space of the open `W`. -/
theorem zariskiIsoG_inv_φ_heq (T : Scheme.{u}) (W : T.Opens) :
    HEq (EtaleSiteHom.φ (zariskiIsoG T W).inv) (𝟙 (AlgSpace.ofScheme.obj W.toScheme)) :=
  HEq.rfl

end HodgeAtoms.Stack
