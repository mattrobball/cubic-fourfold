module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.comp.incl.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_groupoid

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- A fully faithful map of groupoids on the slice remains fully faithful
after extension to the category of schemes. -/
theorem sliceExtensionMap_fullyFaithful {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (a : F ⟶ G)
    (hg : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (ha : ∀ U : Over S, (a.app ⟨op U⟩).toFunctor.Full ∧
      (a.app ⟨op U⟩).toFunctor.Faithful) (T : Scheme.{0}) :
    ((sliceExtensionMap a).app ⟨op T⟩).toFunctor.Full ∧
    ((sliceExtensionMap a).app ⟨op T⟩).toFunctor.Faithful := by
  let L := ((sliceExtensionMap a).app ⟨op T⟩).toFunctor
  have hG : IsGroupoid ((sliceExtension G).obj ⟨op T⟩) := sliceExtension_isGroupoid hg T
  have rep (x : (totalProj F).Fiber T) :
      ∃ (g : T ⟶ S) (u : F.obj ⟨op (Over.mk g)⟩), (inclFibre (F := F) T g).obj u = x :=
    ⟨SliceExtension.g x,_,SliceExtension.mk_eta x⟩
  have lift (x y : (totalProj F).Fiber T) (m : L.obj x ⟶ L.obj y) :
      ∃! f : x ⟶ y, L.map f = m := by
    obtain ⟨g,u,rfl⟩ := rep x
    obtain ⟨g',v,rfl⟩ := rep y
    have he : g = g' := by
      have h := asIso m
      change ((inclFibre (F := F) T g) ⋙ L).obj u ≅ ((inclFibre (F := F) T g') ⋙ L).obj v at h
      rw [show inclFibre (F := F) T g ⋙ L = _ from sliceMap_inclFibre_eq a T g,
        show inclFibre (F := F) T g' ⋙ L = _ from sliceMap_inclFibre_eq a T g'] at h
      exact eq_of_inclFibre_iso h
    subst g'
    let I := inclFibre (F := F) T g
    have := (ha (Over.mk g)).1
    have := (ha (Over.mk g)).2
    have : (I ⋙ L).Full := by
      rw [show I ⋙ L = _ from sliceMap_inclFibre_eq a T g]
      exact inferInstanceAs (((a.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) T g)).Full
    have : (I ⋙ L).Faithful := by
      rw [show I ⋙ L = _ from sliceMap_inclFibre_eq a T g]
      exact inferInstanceAs (((a.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) T g)).Faithful
    obtain ⟨k,hk⟩ := (I ⋙ L).map_surjective (X := u) (Y := v) m
    refine ⟨I.map k,hk,?_⟩
    intro f hf
    obtain ⟨t,rfl⟩ := I.map_surjective f
    exact congrArg I.map ((I ⋙ L).map_injective (hf.trans hk.symm))
  exact ⟨⟨fun {x y} f => (lift x y f).exists⟩,⟨fun {x y f g} h =>
    (lift x y (L.map g)).unique h rfl⟩⟩

/-- Membership in the essential image of a slice extension can be tested
in the summand indexed by the actual structure map. -/
theorem sliceExtensionMap_essImage {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (a : F ⟶ G)
    {T : Scheme.{0}} (z : (totalProj G).Fiber T) :
    ((sliceExtensionMap a).app ⟨op T⟩).toFunctor.essImage z ↔
      (a.app ⟨op z.val.base⟩).toFunctor.essImage z.val.fiber := by
  obtain ⟨⟨⟨U,⟨⟨⟩⟩,g⟩,x⟩,h⟩ := z
  change U = T at h
  subst U
  change ((sliceExtensionMap a).app ⟨op T⟩).toFunctor.essImage
    ((inclFibre (F := G) T g).obj x) ↔
    (a.app ⟨op (Over.mk g)⟩).toFunctor.essImage x
  constructor
  · rintro ⟨y,⟨e⟩⟩
    obtain ⟨g',u,rfl⟩ : ∃ (g' : T ⟶ S) (u : F.obj ⟨op (Over.mk g')⟩),
        (inclFibre (F := F) T g').obj u = y := ⟨SliceExtension.g y,_,SliceExtension.mk_eta y⟩
    rw [sliceMap_obj_inclFibre_eq] at e
    have he := eq_of_inclFibre_iso e
    subst g'
    exact ⟨u,⟨(inclFibre (F := G) T g).preimageIso e⟩⟩
  · rintro ⟨y,⟨e⟩⟩
    exact ⟨(inclFibre (F := F) T g).obj y,
      ⟨eqToIso (sliceMap_obj_inclFibre_eq a T g y) ≪≫ (inclFibre (F := G) T g).mapIso e⟩⟩

end HodgeAtoms.Stack
