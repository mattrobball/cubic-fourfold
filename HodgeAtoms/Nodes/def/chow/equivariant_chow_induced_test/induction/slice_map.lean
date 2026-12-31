module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientComparison

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
set_option quotPrecheck false in
local notation "Ext(" X "," Y ")" a:max =>
  StackOver.ofSliceMap (X).property.1 (Y).property.1 (X).property.2 (Y).property.2 a

variable {S : Scheme.{u}} {X Y Z : FppfSliceStack S}

/-- The extension of a composite of slice maps is the composite of the extensions. -/
theorem ofSliceMap_comp_iso (a : X.val ⟶ Y.val) (b : Y.val ⟶ Z.val) :
    Nonempty (@Iso ((OnBase X).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor) _
      (((Ext(X,Y) a).left : (OnBase X).X.toSchPseudofunctor ⟶ (OnBase Y).X.toSchPseudofunctor) ≫
        ((Ext(Y,Z) b).left : (OnBase Y).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor))
      (Ext(X,Z) (a ≫ b)).left) :=
  ⟨StackOver.ofSliceMapComp X.property.1 Y.property.1 Z.property.1
    X.property.2 Y.property.2 Z.property.2 a b (a ≫ b)
    (Pseudofunctor.CoGrothendieck.mapCompIso a b).symm (fun _ => rfl)⟩

/-- Slice maps with isomorphic total functors over the base have isomorphic extensions. -/
theorem ofSliceMap_iso_of_total {a b : X.val ⟶ Y.val}
    (h : ∃ e : Pseudofunctor.CoGrothendieck.map a ≅ Pseudofunctor.CoGrothendieck.map b,
      ∀ x, (Pseudofunctor.CoGrothendieck.forget Y.val).map (e.hom.app x) = 𝟙 x.base) :
    Nonempty (@Iso ((OnBase X).X.toSchPseudofunctor ⟶ (OnBase Y).X.toSchPseudofunctor) _
      (Ext(X,Y) a).left (Ext(X,Y) b).left) := by
  obtain ⟨e, he⟩ := h
  exact StackOver.ofSliceMap_congr X.property.1 Y.property.1 X.property.2 Y.property.2 a b e he

end HodgeAtoms.Stack
