module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# 2-Cartesian squares over a closed substack and an equivalence

A 2-Cartesian square over the inclusion of a closed substack `D` of `E` gives one over the
inclusion of the inverse image of `D` under an equivalence `W ⟶ E`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A 2-Cartesian square over the inclusion of the inverse image of a closed substack `V` pastes
with the square of the inverse image. -/
private theorem exists_isTwoCartesian_of_inverseImage {S : Scheme.{u}}
    {W E C J : StackInGroupoids.{u}} (b : StackInGroupoids.Hom W (schemeStack S))
    (k : StackInGroupoids.Hom E W) (V : ClosedSubstack W) (i : StackInGroupoids.Hom J C)
    (f : StackInGroupoids.Hom C E) :
    ∀ D : ClosedSubstack E, V.inverseImage k = D →
      (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
       ∃ t : StackInGroupoids.Hom J D.toStack, IsTwoCartesian t i D.objects.ι f) →
      letI : V.objects.IsClosedUnderMapObj := V.isClosedUnderMapObj
      ∃ t : StackInGroupoids.Hom J V.toStack, IsTwoCartesian t i V.objects.ι (f.vcomp k) := by
  rintro _ rfl ⟨t, ht⟩
  let WS : StackOver S := ⟨W, b⟩
  let ES : StackOver S := ⟨E, k.vcomp b⟩
  let kS : StackOver.Hom ES WS := CategoryTheory.Over.homMk k rfl
  exact ⟨_, isTwoCartesian_paste_left (cartier_inverseImage_lift_isTwoCartesian kS V) ht rfl rfl⟩

/-- Let `w : W ⟶ E` be an equivalence of stacks and `D` a closed substack of `E`. A 2-Cartesian
square over the inclusion of `D` with bottom `f : C ⟶ E` gives one with the same left side over the
inclusion of the inverse image of `D`, with bottom `f` followed by the inverse of `w`. -/
theorem exists_isTwoCartesian_inverseImage {S : Scheme.{u}}
    {W E C J : StackInGroupoids.{u}} (b : StackInGroupoids.Hom W (schemeStack S))
    (w : Bicategory.Equivalence W.toSchPseudofunctor E.toSchPseudofunctor)
    (D : ClosedSubstack E) (i : StackInGroupoids.Hom J C) (f : StackInGroupoids.Hom C E)
    (h : letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
      ∃ t : StackInGroupoids.Hom J D.toStack, IsTwoCartesian t i D.objects.ι f) :
    letI : (ClosedSubstack.inverseImage (X := W) (Y := E) D w.hom).objects.IsClosedUnderMapObj :=
      (ClosedSubstack.inverseImage (X := W) (Y := E) D w.hom).isClosedUnderMapObj
    ∃ t : StackInGroupoids.Hom J (ClosedSubstack.inverseImage (X := W) (Y := E) D w.hom).toStack,
      IsTwoCartesian t i (ClosedSubstack.inverseImage (X := W) (Y := E) D w.hom).objects.ι
        (f.vcomp w.inv) := by
  refine exists_isTwoCartesian_of_inverseImage b w.inv _ i f D ?_ h
  have hext : ∀ P Q : E.toSchPseudofunctor.ObjectProperty, P.prop = Q.prop → P = Q := by
    rintro ⟨_⟩ ⟨_⟩ rfl
    rfl
  refine ClosedSubstack.ext (hext _ _ ?_)
  funext T x
  have hiso : (w.hom.app T).toFunctor.obj ((w.inv.app T).toFunctor.obj x) ≅ x :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.counit T)).app x
  have hcl := D.isClosedUnderIsomorphisms
  have hclT := Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
    (P := D.objects) T
  refine propext ((ClosedSubstack.mem_inverseImage_iff _ _ T x).trans
    ((ClosedSubstack.mem_inverseImage_iff _ _ T _).trans ⟨fun h => ?_, fun h => ?_⟩))
  · exact (D.objects.prop T).prop_of_iso hiso h
  · exact (D.objects.prop T).prop_of_iso hiso.symm h

end HodgeAtoms.Stack
