module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For `g : X' ⟶ X` between Deligne–Mumford stacks, any section obtained by evaluating
`structureSheafRingMap g hX hX'` at `U` on `u` and then at `V` on `q` lies in the range
of the structure map of `inducedEtaleRingedToposMorphism g hX hX'` at `V`. -/
theorem structureSheafRingMap_mem_range_structureMap
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (u : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U))
    (q : ((sectionPairFunctor g hX hX').obj U).obj.obj (op V)) :
    ∃ t : ((Sheaf.ringedInverseImage (inducedEtaleGeometricMorphism g hX hX')).obj
        (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op V),
      (inducedEtaleRingedToposMorphism g hX hX').structureMap.hom.app (op V) t =
        ((structureSheafRingMap g hX hX').hom.app (op U) u).hom.app (op V) q := by
  let gm := inducedEtaleGeometricMorphism g hX hX'
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let R_X' := structureSheafCommRing X'.toSchPseudofunctor
  let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm
  let v_U : (sectionPairFunctor g hX hX').obj U ⟶
      (sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
        ((Sheaf.ringedInverseImage gm).obj R_X) :=
    (adj.unit.app R_X).hom.app (op U) u
  refine ⟨v_U.hom.app (op V) q, ?_⟩
  have hadj : adj.unit.app R_X ≫ (Sheaf.ringedDirectImage gm).map
      (inducedEtaleRingedToposMorphism g hX hX').structureMap =
      structureSheafRingMap g hX hX' :=
    (adj.homEquiv_unit R_X R_X'
      ((adj.homEquiv R_X R_X').symm (structureSheafRingMap g hX hX'))).symm.trans
      (Equiv.apply_symm_apply _ _)
  have hcon := congrArg (fun m : R_X ⟶ (Sheaf.ringedDirectImage gm).obj R_X' =>
    (m.hom.app (op U)).hom u) hadj
  exact congrArg (fun m : (sectionPairFunctor g hX hX').obj U ⟶
    (sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj R_X' =>
      m.hom.app (op V) q) hcon

end HodgeAtoms.Stack
