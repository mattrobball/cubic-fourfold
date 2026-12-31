module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
import all HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The restricted derived descent isomorphism written as its three factors. -/
theorem fixedObstructionDescentIso_def
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K) :
    fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ =
      (dmDerivedPullbackSquareOfTwoCell i p' p h before hX hF hTX hTF).app K ≪≫
        (dmStackDerivedPullback h hTX hTF).mapIso δ ≪≫
        ((dmDerivedPullbackSquareOfTwoCell i a' a h after hX hF hTX hTF).app K).symm :=
  by rfl

end HodgeAtoms
