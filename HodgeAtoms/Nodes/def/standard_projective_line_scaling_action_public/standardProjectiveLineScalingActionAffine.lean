module

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k index : Type u} [CommRing k] [Subsingleton index] [Inhabited index]

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme k index)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

local notation "Pline[" B "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)




set_option hygiene false in
local notation "Zbase" => Spec (CommRingCat.of (ULift.{u} ℤ))
set_option hygiene false in
local notation "TorusZ" => TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) (ULift.{u} (Fin 1))

/-- The integral seed action given by `a • [x:y] = [x:ay]`. -/
@[instance_reducible, blueprint "HodgeAtoms.standardProjectiveLineScalingActionAffine"]
noncomputable def standardProjectiveLineScalingActionAffine :
    ModObj (Grp.X TorusZ) Pline[Zbase] :=
  projectiveLineChartAction (k := ULift.{u} ℤ) (index := ULift.{u} (Fin 1))

set_option maxHeartbeats 1200000


section ProductAction





end ProductAction

end HodgeAtoms
