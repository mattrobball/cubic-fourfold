module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import Mathlib.CategoryTheory.Sites.Sheafification
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem structureSheafComparison_hom_inv_app_apply {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (hRing : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}))
    (hComm : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ((sheafCompose (etaleTopology X.toSchPseudofunctor)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
      (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op V)) :
    (isoSheafify (etaleTopology X.toSchPseudofunctor) hRing).inv.app (op V)
        ((structureSheafComparison X).hom.hom.app (op V) s) =
      (isoSheafify (etaleTopology X.toSchPseudofunctor) hComm).inv.app (op V) s := by
  have hnat : (structureSheafComparison X).hom.hom =
      ((Functor.whiskeringRight _ _ _).obj (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (isoSheafify (etaleTopology X.toSchPseudofunctor) hComm).inv ≫
        (isoSheafify (etaleTopology X.toSchPseudofunctor) hRing).hom := by
    rfl
  have keyR : ∀ (hP : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}))
      (t : (structurePresheaf X.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj (op V)),
      (sheafifyLift (etaleTopology X.toSchPseudofunctor)
          (𝟙 (structurePresheaf X.toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1})) hP).app (op V)
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op V) t) = t := by
    intro hP t
    have h := congrFun (congrArg (fun f => f.app (op V))
      (CategoryTheory.toSheafify_sheafifyLift (etaleTopology X.toSchPseudofunctor)
        (𝟙 (structurePresheaf X.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})) hP)) t
    exact h
  rw [hnat]
  simp only [NatTrans.comp_app, isoSheafify_inv, isoSheafify_hom, Functor.whiskeringRight_obj_map,
    Functor.whiskerRight_app]
  exact keyR hRing _

theorem structureSheafComparison_inv_inv_app_apply {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (hRing : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}))
    (hComm : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (structureSheaf X.toSchPseudofunctor).obj.obj (op V)) :
    (isoSheafify (etaleTopology X.toSchPseudofunctor) hComm).inv.app (op V)
        ((structureSheafComparison X).inv.hom.app (op V) s) =
      (isoSheafify (etaleTopology X.toSchPseudofunctor) hRing).inv.app (op V) s := by
  have hnat : (structureSheafComparison X).inv.hom =
      (isoSheafify (etaleTopology X.toSchPseudofunctor) hRing).inv ≫
        ((Functor.whiskeringRight _ _ _).obj (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (isoSheafify (etaleTopology X.toSchPseudofunctor) hComm).hom := by
    rfl
  have keyC : ∀ (hP : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor))
      (t : (structurePresheaf X.toSchPseudofunctor).obj (op V)),
      (sheafifyLift (etaleTopology X.toSchPseudofunctor)
          (𝟙 (structurePresheaf X.toSchPseudofunctor)) hP).app (op V)
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor)).app (op V) t) = t := by
    intro hP t
    have h := congrFun (congrArg (fun f => f.app (op V))
      (CategoryTheory.toSheafify_sheafifyLift (etaleTopology X.toSchPseudofunctor)
        (𝟙 (structurePresheaf X.toSchPseudofunctor)) hP)) t
    exact h
  rw [hnat]
  simp only [NatTrans.comp_app, isoSheafify_inv, isoSheafify_hom, Functor.whiskeringRight_obj_map,
    Functor.whiskerRight_app]
  exact keyC hComm _

end HodgeAtoms.Stack
