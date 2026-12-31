module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.presentationCompatibleSubconeInclusion

namespace HodgeAtoms.Stack

open TauCeti.AlgebraicGeometry

universe u


end HodgeAtoms.Stack

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "B" => Spec (CommRingCat.of ℂ)


/-- The closed subcone pulls back to the indicated closed substack of the chart. -/
def IsConeFibreProduct {S : Scheme.{u}} {X : StackOver S} {Ecal : StackInGroupoids.{u}}
    (cone : PresentationCompatibleClosedSubconeStack X Ecal)
    {total : StackInGroupoids.{u}} (toEcal : StackInGroupoids.Hom total Ecal)
    (CG : ClosedSubstack total) : Prop :=
  let P : total.toSchPseudofunctor.ObjectProperty := CG.objects
  letI : P.IsClosedUnderMapObj := CG.isClosedUnderMapObj
  ∃ toCone : StackInGroupoids.Hom CG.toStack cone.subcone.toStack,
    IsTwoCartesian toCone P.ι (presentationCompatibleSubconeInclusion cone) toEcal



section







end



section





end

end HodgeAtoms.Stack
