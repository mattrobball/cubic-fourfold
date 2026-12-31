module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalHyperplaneClass
import all HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalHyperplaneClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The relative hyperplane class is minus the raw Euler class of the exceptional ideal
restricted to the divisor. -/
theorem masterExceptionalHyperplaneClass_eq
    (X : Over S) (I : X.left.IdealSheafData)
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model) :
    masterExceptionalHyperplaneClass X I g =
      -algebraicLineBundleComplexFirstChern
        (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.hom))
        ((InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
          g.ordinaryCartier.toInvertibleSheaf) := by
  rfl

end HodgeAtoms
