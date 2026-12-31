module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u v w a b

/-- Pulling a closed substack back through a contravariant functor on a
Grothendieck construction gives a saturated, restriction-stable property.
For the labelled action chart this includes stability under the group action. -/
theorem closedSubstack_property_of_total_chart
    {C : Type v} [Category.{w} C] {F : LocallyDiscrete C ⥤ᵖ Cat.{a,b}}
    {Q : StackInGroupoids.{u}} (J : ClosedSubstack Q)
    (Ψ : F.Grothendieckᵒᵖ ⥤ Q.toSchPseudofunctor.CoGrothendieck) :
    ∃ P : F.ObjectProperty, P.IsClosedUnderMapObj ∧ P.IsClosedUnderIsomorphisms ∧
      ∀ (c : C) (x : F.obj ⟨c⟩),
        let y := Ψ.obj (op ⟨c,x⟩)
        P.prop ⟨c⟩ x ↔ J.objects.prop ⟨op y.base⟩ y.fiber := by
  let H (y : Q.toSchPseudofunctor.CoGrothendieck) :=
    J.objects.prop ⟨op y.base⟩ y.fiber
  have down {x y : Q.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (hy : H y) : H x := by
    have := J.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op x.base⟩
    have := J.isClosedUnderMapObj
    have := Q.isGroupoid x.base
    exact (J.objects.prop ⟨op x.base⟩).prop_of_iso (asIso f.fiber).symm
      (J.objects.map_obj hy f.base.op.toLoc)
  let P : F.ObjectProperty := ⟨fun c x => H (Ψ.obj (op ⟨c.as,x⟩))⟩
  refine ⟨P, ⟨?_⟩, ⟨fun c => ⟨?_⟩⟩, fun _ _ => Iff.rfl⟩
  · intro c d x hx f
    let g : (⟨c.as,x⟩ : F.Grothendieck) ⟶ ⟨d.as,(F.map f).toFunctor.obj x⟩ :=
      ⟨f.as, 𝟙 _⟩
    exact down (Ψ.map g.op) hx
  · intro x y e hx
    let g : (⟨c.as,x⟩ : F.Grothendieck) ⟶ ⟨c.as,y⟩ :=
      ⟨𝟙 _, (F.mapId c).hom.toNatTrans.app x ≫ e.hom⟩
    exact down (Ψ.map g.op) hx

end HodgeAtoms.Stack
