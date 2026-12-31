module

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScaling_associativity
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScaling_unit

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

local notation "scaling" => projectiveLineScalingMorphism (k := k) (index := index)



/-- The action assembled from the affine-base chart morphism and its action laws. -/
@[instance_reducible]
noncomputable def projectiveLineChartAction : ModObj T P where
  smul := scaling
  one_smul := projectiveLineScaling_unit (k := k) (index := index)
  mul_smul := projectiveLineScaling_associativity (k := k) (index := index)



set_option maxHeartbeats 1200000


section ProductAction





end ProductAction

end HodgeAtoms
