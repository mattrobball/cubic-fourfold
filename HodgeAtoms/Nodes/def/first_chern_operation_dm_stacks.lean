module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- On a Deligne–Mumford stack `X`, the canonical comparison morphism from `structureSheaf X` to
the underlying ring sheaf of `structureSheafCommRing X` is an isomorphism (it coincides with the
inverse of `structureSheafComparison X`). -/
theorem structureSheaf_to_ringCatSheaf_isIso
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    IsIso (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
        RingCat.{u + 1}).homEquiv
        (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u + 1})
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor))).symm
      (Functor.whiskerRight
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor))
        (forget₂ CommRingCat RingCat))) ∧
      ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
          RingCat.{u + 1}).homEquiv
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u + 1})
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.toSchPseudofunctor))).symm
        (Functor.whiskerRight
          (toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor))
          (forget₂ CommRingCat RingCat)) = (structureSheafComparison X).inv := by
  let e := (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
    RingCat.{u + 1}).homEquiv
    (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u + 1})
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
  have hEq : e.symm (Functor.whiskerRight
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor))
        (forget₂ CommRingCat RingCat)) = (structureSheafComparison X).inv := by
    apply e.injective
    refine (e.apply_symm_apply _).trans ?_
    change Functor.whiskerRight
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor))
        (forget₂ CommRingCat RingCat) =
      toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat) ≫
        (structureSheafComparison X).inv.hom
    dsimp [structureSheafComparison]
    let ir := CategoryTheory.isoSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf_isSheaf X)
    change Functor.whiskerRight
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor))
        (forget₂ CommRingCat RingCat) =
      ir.hom ≫ ir.inv ≫
        Functor.whiskerRight
          (toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor))
          (forget₂ CommRingCat RingCat)
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  change IsIso (e.symm _) ∧ e.symm _ = (structureSheafComparison X).inv
  constructor
  · rw [hEq]
    exact Iso.isIso_inv (structureSheafComparison X)
  · exact hEq








end HodgeAtoms.Stack
