module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConeFibreProduct
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConeFibreProduct
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

universe u

/-- Point lift for a cone fibre product: a point of the chart mapping to a
point of the subcone lifts to a point of the pulled-back closed substack. -/
theorem IsConeFibreProduct.exists_object_lift {S : Scheme.{u}} {X : StackOver S}
    {Ecal : StackInGroupoids.{u}} (cone : PresentationCompatibleClosedSubconeStack X Ecal)
    {total : StackInGroupoids.{u}} (toEcal : StackInGroupoids.Hom total Ecal)
    (CG : ClosedSubstack total) (h : IsConeFibreProduct cone toEcal CG)
    {T : Scheme.{u}} {v : total.toSchPseudofunctor.obj ⟨op T⟩}
    {e : cone.subcone.toStack.toSchPseudofunctor.obj ⟨op T⟩}
    (i : ((toEcal.app ⟨op T⟩).toFunctor.obj v) ≅
      ((presentationCompatibleSubconeInclusion cone).app ⟨op T⟩).toFunctor.obj e) :
    letI : CG.objects.IsClosedUnderMapObj := CG.isClosedUnderMapObj
    ∃ c : CG.objects.fullsubcategory.obj ⟨op T⟩, Nonempty
      ((CG.objects.ι.app ⟨op T⟩).toFunctor.obj c ≅ v) := by
  obtain ⟨toCone, hcart⟩ := h
  obtain ⟨cell, hliftEquiv⟩ := hcart.exists_lift_isEquivalence
  letI := CG.isClosedUnderMapObj
  let p : Limits.CategoricalPullback
      (((presentationCompatibleSubconeInclusion cone).app ⟨op T⟩).toFunctor)
      ((toEcal.app ⟨op T⟩).toFunctor) :=
    { fst := e, snd := v, iso := i.symm }
  letI := hliftEquiv (op T)
  let eqv := CategoryTheory.Functor.asEquivalence
    (((TauCeti.Stack.twoFiberProduct.lift _ _ _ _ cell).app ⟨op T⟩).toFunctor)
  refine ⟨eqv.inverse.obj p, ⟨?_⟩⟩
  have isoSnd := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (presentationCompatibleSubconeInclusion cone) toEcal toCone CG.objects.ι cell) ⟨op T⟩)).app (eqv.inverse.obj p)
  exact isoSnd.symm ≪≫
    (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (presentationCompatibleSubconeInclusion cone)
      toEcal).app ⟨op T⟩).toFunctor.mapIso (CategoryTheory.asIso (eqv.counit.app p)))

/-- The square of a cone fibre product is 2-Cartesian. -/
theorem IsConeFibreProduct.exists_isTwoCartesian {S : Scheme.{0}} {X : StackOver S}
    {Ecal : StackInGroupoids.{0}} {cone : PresentationCompatibleClosedSubconeStack X Ecal}
    {total : StackInGroupoids.{0}} {toEcal : StackInGroupoids.Hom total Ecal}
    {CG : ClosedSubstack total} (h : IsConeFibreProduct cone toEcal CG) :
    letI : CG.objects.IsClosedUnderMapObj := CG.isClosedUnderMapObj
    ∃ toCone : StackInGroupoids.Hom CG.toStack cone.subcone.toStack,
      IsTwoCartesian toCone CG.objects.ι (presentationCompatibleSubconeInclusion cone) toEcal := h

end HodgeAtoms.Stack
