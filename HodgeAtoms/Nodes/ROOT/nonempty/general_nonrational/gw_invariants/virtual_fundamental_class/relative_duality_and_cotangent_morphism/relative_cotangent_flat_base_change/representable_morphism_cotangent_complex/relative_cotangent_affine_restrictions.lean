module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

@[expose] public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

open scoped Pseudofunctor.StrongTrans
open AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false in
theorem etaleAssociatedModuleFunctor_preservesZeroMorphisms [UnivLE.{v, u + 1}]
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) :
    (etaleAssociatedModuleFunctor.{u, v} R U eU).PreservesZeroMorphisms := by
  unfold etaleAssociatedModuleFunctor
  refine @Functor.preservesZeroMorphisms_comp _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · constructor
    intro I J
    ext V : 1
    change ModuleCat.ExtendScalars.map'.{u + 1, u, u + 1}
      (ULift.ringEquiv.symm.toRingHom : R →+* ULift.{u + 1} R)
      (ModuleCat.ofHom ((Shrink.linearEquiv.{u + 1} R J).symm.toLinearMap.comp
        ((0 : I ⟶ J).hom.comp (Shrink.linearEquiv.{u + 1} R I).toLinearMap))) = 0
    simp [ModuleCat.ExtendScalars.map']
  · refine @Functor.preservesZeroMorphisms_comp _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    · refine @Functor.preservesZeroMorphisms_of_isLeftAdjoint _ _ _ _ _ _ _ ?_
      exact (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1} _).isLeftAdjoint
    · infer_instance


end HodgeAtoms.Stack
