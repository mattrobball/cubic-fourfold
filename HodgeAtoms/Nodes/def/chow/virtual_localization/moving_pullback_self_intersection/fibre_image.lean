module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.stack_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image

public import HodgeAtoms.Nodes.«def».chow.stack_points.api

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On a possibly nonreduced fibre the factorization through the zero section must hold
on all schemes. For the other inclusion, field points suffice by integrality. -/
theorem closedImage_eq_section_of_field_lifts {B : Scheme.{u}} {C W V : StackOver B}
    (p : StackOver.Hom C W) (e : StackOver.Hom C V) (he : IsClosedImmersion e.left)
    (z : StackInGroupoids.Hom W.X V.X)
    (T : IntegralClosedSubstack W) (F : ClosedSubstack C.X)
    (hp : F ≤ T.W.inverseImage p.left)
    (hz : ∀ (S : Scheme.{u}) (x : C.X.toSchPseudofunctor.obj ⟨op S⟩),
      F.objects.prop ⟨op S⟩ x →
      Nonempty ((e.left.app ⟨op S⟩).toFunctor.obj x ≅
        (z.app ⟨op S⟩).toFunctor.obj ((p.left.app ⟨op S⟩).toFunctor.obj x)))
    (hl : ∀ a : StackFieldPoint T.W.toStack.toSchPseudofunctor,
      ∃ (S : Scheme.{u}) (hS : IsSpecOfField S)
        (x : C.X.toSchPseudofunctor.obj ⟨op S⟩), F.objects.prop ⟨op S⟩ x ∧
        StackPoints.mk (X := W.X) ⟨a.S, a.isSpecOfField, a.x.obj⟩ =
          StackPoints.mk ⟨S, hS, (p.left.app ⟨op S⟩).toFunctor.obj x⟩) :
    ∀ (S : Scheme.{u}) (y : V.X.toSchPseudofunctor.obj ⟨op S⟩),
      (∃ w : W.X.toSchPseudofunctor.obj ⟨op S⟩, T.W.objects.prop ⟨op S⟩ w ∧
        Nonempty ((z.app ⟨op S⟩).toFunctor.obj w ≅ y)) ↔
      ∃ x : C.X.toSchPseudofunctor.obj ⟨op S⟩, F.objects.prop ⟨op S⟩ x ∧
        Nonempty ((e.left.app ⟨op S⟩).toFunctor.obj x ≅ y) := by
  let g : StackOver.Hom (F.toStackOver C) V :=
    @CategoryStruct.comp (Over (schemeStack B)) _
      (F.toStackOver C).toOver C.toOver V.toOver (F.inclusionOver C) e
  have hg : IsClosedImmersion g.left :=
    closedImmersionCompositionOnStacks (F.inclusionOver C).left e.left F.isClosedImmersion he
  obtain ⟨A, -, -, -, ha⟩ := closedSubstack_of_stackClosedImmersion g hg
  let f := (T.W.inclusionOver W).left.vcomp z
  have hm (a : StackFieldPoint T.W.toStack.toSchPseudofunctor) :
      A.objects.prop ⟨op a.S⟩ ((f.app ⟨op a.S⟩).toFunctor.obj a.x) := by
    obtain ⟨S, hS, x, hx, heq⟩ := hl a
    let b := (p.left.app ⟨op S⟩).toFunctor.obj x
    have hb : A.objects.prop ⟨op S⟩ ((z.app ⟨op S⟩).toFunctor.obj b) :=
      (ha S _).mpr ⟨⟨x, hx⟩, hz S x hx⟩
    have ht := (A.inverseImage z).mem_of_points_eq
      ⟨a.S, a.isSpecOfField, a.x.obj⟩ ⟨S, hS, b⟩ heq
      ((ClosedSubstack.mem_inverseImage_iff A z _ b).mpr hb)
    exact (ClosedSubstack.mem_inverseImage_iff A z _ a.x.obj).mp ht
  intro S y
  constructor
  · rintro ⟨w, hw, ⟨i⟩⟩
    have : (A.objects.prop ⟨op S⟩).IsClosedUnderIsomorphisms :=
      A.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    have ha' := IntegralClosedSubstack.map_mem_of_fieldPoints T f A hm ⟨op S⟩ ⟨w, hw⟩
    obtain ⟨x, hx⟩ := (ha S y).mp ((A.objects.prop ⟨op S⟩).prop_of_iso i ha')
    exact ⟨x.obj, x.property, hx⟩
  · rintro ⟨x, hx, ⟨i⟩⟩
    exact ⟨_, (ClosedSubstack.mem_inverseImage_iff T.W p.left _ x).mp
      (ClosedSubstack.le_iff.mp hp _ x hx), ⟨(hz S x hx).some.symm ≪≫ i⟩⟩

end HodgeAtoms.Stack
