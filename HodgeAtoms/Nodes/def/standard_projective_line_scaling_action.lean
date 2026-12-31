module


public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action.fixed_endpoints.proj_endpoint
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint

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

/-- Both coordinate endpoints are fixed as sections over the base scheme. -/
@[blueprint "def.standard_projective_line_scaling_action.fixed_endpoints"]
theorem scalingActionEndpoint_fixed (i : Fin 2) :
    (T ◁ scalingActionEndpoint (B := S) i) ≫ scaling =
      snd T (𝟙_ (Over S)) ≫ scalingActionEndpoint (B := S) i := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change _ ≫ (P).hom = _ ≫ (P).hom
    exact (Over.w _).trans (Over.w _).symm
  · exact scalingActionEndpoint_fixed_proj (k := k) (index := index) i





set_option maxHeartbeats 1200000


section ProductAction





end ProductAction

end HodgeAtoms
