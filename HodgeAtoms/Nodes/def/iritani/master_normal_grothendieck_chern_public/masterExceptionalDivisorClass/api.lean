module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
import all HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- Unfolding equation: the exceptional divisor class `[D] = c₁(O_{X̃}(D))` is minus the raw
Euler class of the dual exceptional Cartier line bundle on the ordinary blowup. -/
theorem masterExceptionalDivisorClass_eq
    (X : Over S) (I : X.left.IdealSheafData)
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model) :
    masterExceptionalDivisorClass X I g =
      -algebraicLineBundleComplexFirstChern Bl[X,I] g.ordinaryCartier.toInvertibleSheaf.dual := by
  rfl

end HodgeAtoms
