module

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProduct_laws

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






set_option maxHeartbeats 1200000


section ProductAction

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]
variable {M Y : C} [MonObj M]



/-- The product of the trivial action on `B` and the action `a` on `Y`. -/
@[instance_reducible, blueprint "def.standard_projective_line_scaling_action.product_action"]
noncomputable def projectiveLineScalingProductAction (B : C) (a : ModObj M Y) : ModObj M (B ⊗ Y) where
  smul := projectiveLineScalingProductMorphism B a
  one_smul := (projectiveLineScalingProduct_laws B a).1
  mul_smul := (projectiveLineScalingProduct_laws B a).2

end ProductAction

end HodgeAtoms
