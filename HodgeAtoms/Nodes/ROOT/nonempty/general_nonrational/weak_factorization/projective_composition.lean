module

public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian

public section

universe u

open CategoryTheory
open AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition"]
theorem «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition» :
    (∀ {X Y : Scheme.{u}} (e : X ≅ Y),
      IsGrothendieckProjective e.hom) ∧
    (∀ {X Y S : Scheme.{u}} [IsNoetherian S]
      (f : X ⟶ Y) (g : Y ⟶ S)
      [IsGrothendieckProjective f] [IsGrothendieckProjective g],
      IsGrothendieckProjective (f ≫ g)) := by
  constructor
  · intro X Y e
    exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective»
      X Y e.hom
  · intro X Y S hS f g hf hg
    exact composition_projective X Y S f g
