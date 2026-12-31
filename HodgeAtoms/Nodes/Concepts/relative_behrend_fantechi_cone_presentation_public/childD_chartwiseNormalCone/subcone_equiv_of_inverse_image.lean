module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.cone_consequences

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A closed substack equal to the inverse image of another closed substack along an equivalence
of stacks is fiberwise equivalent to that closed substack, compatibly with the inclusions. -/
theorem exists_fiberwiseEquiv_of_inverseImage_eq {W E : StackInGroupoids.{0}}
    (w : Bicategory.Equivalence W.toSchPseudofunctor E.toSchPseudofunctor)
    (C : ClosedSubstack W) (I : ClosedSubstack E)
    (h : I.inverseImage w.hom = C) :
    ∃ l : StackInGroupoids.Hom C.toStack I.toStack,
      l.IsFiberwiseEquiv ∧
        (letI : I.objects.IsClosedUnderMapObj := I.isClosedUnderMapObj
         letI : C.objects.IsClosedUnderMapObj := C.isClosedUnderMapObj
         Pseudofunctor.StrongTrans.vcomp l
             (Pseudofunctor.ObjectProperty.ι I.objects) =
           Pseudofunctor.StrongTrans.vcomp
             (Pseudofunctor.ObjectProperty.ι C.objects) w.hom) := by
  let φ : StackInGroupoids.Hom C.toStack E :=
    letI : C.objects.IsClosedUnderMapObj := C.isClosedUnderMapObj
    Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.ObjectProperty.ι C.objects) w.hom
  have hφ_app : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (φ.app T).toFunctor = (C.objects.prop T).ι ⋙ (w.hom.app T).toFunctor := by
    intro T
    rfl
  have hmem : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : C.toStack.toSchPseudofunctor.obj T),
      I.objects.prop T ((φ.app T).toFunctor.obj x) := by
    intro T x
    rw [hφ_app T]
    have hprop : C.objects.prop T x.obj := x.property
    have hprop' : (I.inverseImage w.hom).objects.prop T x.obj := by
      rw [h]
      exact hprop
    have hm := (ClosedSubstack.mem_inverseImage_iff I w.hom T x.obj).mp hprop'
    simpa only [CategoryTheory.Functor.comp_obj, CategoryTheory.ObjectProperty.ι_obj] using hm
  have hFull : ∀ T, (φ.app T).toFunctor.Full := by
    intro T
    rw [hφ_app T]
    haveI : (C.objects.prop T).ι.Full := inferInstance
    haveI : (w.hom.app T).toFunctor.Full :=
      (bicategoryEquivalence_app_isEquivalence w T).full
    infer_instance
  have hFaith : ∀ T, (φ.app T).toFunctor.Faithful := by
    intro T
    rw [hφ_app T]
    haveI : (C.objects.prop T).ι.Faithful := inferInstance
    haveI : (w.hom.app T).toFunctor.Faithful :=
      (bicategoryEquivalence_app_isEquivalence w T).faithful
    infer_instance
  have hEss : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : E.toSchPseudofunctor.obj T), I.objects.prop T x →
      ∃ y : C.toStack.toSchPseudofunctor.obj T,
        Nonempty ((φ.app T).toFunctor.obj y ≅ x) := by
    intro T x hx
    haveI hwT : (w.hom.app T).toFunctor.IsEquivalence :=
      bicategoryEquivalence_app_isEquivalence w T
    let z : W.toSchPseudofunctor.obj T := (w.hom.app T).toFunctor.objPreimage x
    let e : (w.hom.app T).toFunctor.obj z ≅ x :=
      (w.hom.app T).toFunctor.objObjPreimageIso x
    haveI hIclosed : (I.objects.prop T).IsClosedUnderIsomorphisms :=
      I.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    have hwz : I.objects.prop T ((w.hom.app T).toFunctor.obj z) :=
      (I.objects.prop T).prop_of_iso e.symm hx
    have hCz : C.objects.prop T z := by
      rw [← h]
      exact (ClosedSubstack.mem_inverseImage_iff I w.hom T z).mpr hwz
    refine ⟨⟨z, hCz⟩, ⟨?_⟩⟩
    rw [hφ_app T]
    simpa only [CategoryTheory.Functor.comp_obj, CategoryTheory.ObjectProperty.ι_obj] using e
  let l : StackInGroupoids.Hom C.toStack I.toStack := I.lift φ hmem
  refine ⟨l, ?_, ?_⟩
  · exact closedSubstack_lift_isFiberwiseEquiv I φ hmem hFull hFaith hEss
  · dsimp only [l]
    exact I.lift_comp_inclusion φ hmem

end HodgeAtoms.Stack
