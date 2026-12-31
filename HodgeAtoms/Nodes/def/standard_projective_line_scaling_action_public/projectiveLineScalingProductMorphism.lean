module


public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism

public section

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

/-- The scaling morphism on a product with a trivial first factor.
Its first component is the identity on `B`, and its second component is scaling on `Y`. -/
@[blueprint "def.standard_projective_line_scaling_action.product_morphism"]
noncomputable def projectiveLineScalingProductMorphism (B : C) (a : ModObj M Y) :
    M ⊗ (B ⊗ Y) ⟶ B ⊗ Y :=
  lift (snd M (B ⊗ Y) ≫ fst B Y)
    (lift (fst M (B ⊗ Y)) (snd M (B ⊗ Y) ≫ snd B Y) ≫
      a.smul)



end ProductAction

end HodgeAtoms
