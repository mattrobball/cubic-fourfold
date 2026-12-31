module

public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
import all HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

variable {R : Type u} [CommRing R] (G : Grp (Over (Spec (CommRingCat.of R))))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (Y : Over (Spec (CommRingCat.of R))) [ModObj G.X Y] [IsSeparated Y.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] {r : ℕ}
  (ρ : TauCeti.SplitTorus.groupScheme R (ULift (Fin r)) ⟶ G)

/-- The underlying slice stack of a scheme-action equivariant stack is the
represented slice stack of the scheme. -/
theorem schemeActionEquivariantChowStack_stack_val :
    (schemeActionEquivariantChowStack G Y ρ).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Y) :=
  (stackActionQuotient_ofScheme G Y).choose_spec.choose_spec.1

/-- The action pseudofunctor of a scheme-action equivariant stack is the
scheme-action-points pseudofunctor, restricted along `ρ`. -/
theorem schemeActionEquivariantChowStack_action_action :
    (schemeActionEquivariantChowStack G Y ρ).action.action =
      (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
        (schemeActionPoints G Y ⋙ discreteCat.{u, u + 1}).toPseudofunctor' :=
  congrArg (fun F => (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp F)
    (stackActionQuotient_ofScheme G Y).choose_spec.choose_spec.2.1

end HodgeAtoms.Stack
