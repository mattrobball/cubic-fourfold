module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import TauCeti.CategoryTheory.Sites.CommRingCat

namespace HodgeAtoms.Stack

open TauCeti.AlgebraicGeometry

universe u


end HodgeAtoms.Stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "B" => Spec (CommRingCat.of ℂ)

/-- The inclusion of the closed subcone into its ambient cone stack. -/
def presentationCompatibleSubconeInclusion {S : Scheme.{u}} {X : StackOver S}
    {Ecal : StackInGroupoids.{u}}
    (cone : PresentationCompatibleClosedSubconeStack X Ecal) :
    StackInGroupoids.Hom cone.subcone.toStack Ecal :=
  let P : Ecal.toSchPseudofunctor.ObjectProperty := cone.subcone.objects
  letI : P.IsClosedUnderMapObj := cone.subcone.isClosedUnderMapObj
  P.ι




section







end



section





end

end HodgeAtoms.Stack
