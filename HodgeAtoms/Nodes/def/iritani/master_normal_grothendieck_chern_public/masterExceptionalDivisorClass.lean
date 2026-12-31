module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import Mathlib.Algebra.Group.Action.Sigma
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.AlgebraicTopology.Cohomology.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)



/-- The exceptional divisor class `[D] = c₁(O_{X̃}(D)) ∈ H²(X̃(ℂ); ℂ)` on the blowup `X̃ = Bl_Z(X)`,
in the exponential-sequence convention: minus the raw Euler class
`algebraicLineBundleComplexFirstChern` of `O_{X̃}(D)`. -/
def masterExceptionalDivisorClass
    (X : Over S) (I : X.left.IdealSheafData)
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model) :
    (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 2 :=
  -algebraicLineBundleComplexFirstChern Bl[X,I] g.ordinaryCartier.toInvertibleSheaf.dual



end HodgeAtoms
