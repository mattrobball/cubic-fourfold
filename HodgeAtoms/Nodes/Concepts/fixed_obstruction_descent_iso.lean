module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Restrict a descent isomorphism on the action groupoid along a map of
action groupoids. Both changes in the order of pullback use the given 2-cells. -/
@[blueprint "fixed_obstruction_descent_iso"]
def fixedObstructionDescentIso
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K) :
    (dmStackDerivedPullback p' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K) ≅
      (dmStackDerivedPullback a' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K) :=
  (dmDerivedPullbackSquareOfTwoCell i p' p h before hX hF hTX hTF).app K ≪≫
    (dmStackDerivedPullback h hTX hTF).mapIso δ ≪≫
    ((dmDerivedPullbackSquareOfTwoCell i a' a h after hX hF hTX hTF).app K).symm

end HodgeAtoms
