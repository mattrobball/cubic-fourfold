module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- If the action and projection agree, the unit law for a transported automorphism
is exactly the identity law for its restriction to the common section. -/
theorem dmDerivedUnitIso_of_eq {X P : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    {p a : StackInGroupoids.Hom P X} {d : StackInGroupoids.Hom X P}
    (e : a = p)
    (hp : Pseudofunctor.StrongTrans.vcomp d p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (ha : Pseudofunctor.StrongTrans.vcomp d a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (E : DerivedCategory (DifferentialStackModules X))
    (α : (dmStackDerivedPullback p hX hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj E) :
    (dmStackDerivedPullback d hP hX).mapIso
        (α ≪≫ (dmStackDerivedPullbackEqualityAppIso a p e hX hP E).symm) =
      dmDerivedUnitIso hX hP inferInstance inferInstance hp ha E ↔
    (dmStackDerivedPullback d hP hX).mapIso α = Iso.refl _ := by
  subst a
  rw [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_symm, Iso.trans_refl,
    dmDerivedUnitIso_eq, Iso.self_symm_id]

end HodgeAtoms
