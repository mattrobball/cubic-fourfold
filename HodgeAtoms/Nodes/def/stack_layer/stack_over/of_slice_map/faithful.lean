module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A map of groupoid-valued functors on schemes over `S` that is faithful on every fibre stays
faithful after extension to all schemes. -/
theorem sliceExtensionMap_faithful {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (a : F ⟶ G)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (ha : ∀ U : Over S, (a.app ⟨op U⟩).toFunctor.Faithful) (T : Scheme.{0}) :
    ((sliceExtensionMap a).app ⟨op T⟩).toFunctor.Faithful := by
  let L := ((sliceExtensionMap a).app ⟨op T⟩).toFunctor
  have hG : IsGroupoid ((totalProj F).Fiber T) := sliceExtension_isGroupoid hF T
  have rep (x : (totalProj F).Fiber T) :
      ∃ (g : T ⟶ S) (u : F.obj ⟨op (Over.mk g)⟩), (inclFibre (F := F) T g).obj u = x :=
    ⟨SliceExtension.g x, _, SliceExtension.mk_eta x⟩
  have key (x y : (totalProj F).Fiber T) (f k : x ⟶ y) (h : L.map f = L.map k) : f = k := by
    obtain ⟨g, u, rfl⟩ := rep x
    obtain ⟨g', v, rfl⟩ := rep y
    have he : g = g' := eq_of_inclFibre_iso (asIso f)
    subst g'
    let I := inclFibre (F := F) T g
    have := ha (Over.mk g)
    have : (I ⋙ L).Faithful := by
      rw [show I ⋙ L = _ from sliceMap_inclFibre_eq a T g]
      exact inferInstanceAs
        (((a.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) T g)).Faithful
    obtain ⟨s, rfl⟩ := I.map_surjective f
    obtain ⟨t, rfl⟩ := I.map_surjective k
    exact congrArg I.map ((I ⋙ L).map_injective h)
  exact ⟨fun {x y f k} h => key x y f k h⟩

end HodgeAtoms.Stack
