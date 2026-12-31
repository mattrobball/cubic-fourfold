module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

theorem puncturedPlaneCoordinate_def (u : ComplexPoint puncturedPlane) (i : Fin 2) :
    puncturedPlaneCoordinate u i = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((u.left ≫ puncturedPlaneOpen.ι).appTop
        (AffineSpace.coord (Spec (CommRingCat.of ℂ)) ⟨i⟩)) := by
  rfl

end HodgeAtoms
