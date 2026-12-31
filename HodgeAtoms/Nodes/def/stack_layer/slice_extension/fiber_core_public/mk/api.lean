module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import all HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

public section

open CategoryTheory Opposite
open scoped Bicategory

universe u v w w'

namespace HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension

/-- Equality of strict fibre objects presented by `mk` holds exactly when the
underlying maps to `S` are equal and the fibre components are equal after
transport along that equality (stated as heterogeneous equality). -/
theorem mk_eq_iff {C : Type u} [Category.{v} C] {S T : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w', w}} {g₁ g₂ : T ⟶ S}
    {x : F.obj ⟨op (Over.mk g₁)⟩} {y : F.obj ⟨op (Over.mk g₂)⟩} :
    mk (F := F) g₁ x = mk (F := F) g₂ y ↔ g₁ = g₂ ∧ HEq x y := by
  constructor
  · intro h
    have hg : g₁ = g₂ := congrArg SliceExtension.g h
    obtain ⟨-, hfiber⟩ :=
      CategoryTheory.Pseudofunctor.CoGrothendieck.ext_iff.mp (congrArg Subtype.val h)
    exact ⟨hg, hfiber⟩
  · rintro ⟨rfl, hfiber⟩
    have hxy : x = y := eq_of_heq hfiber
    subst hxy
    rfl

/-- `mk` is injective in its fibre argument at a fixed map to `S`: equal
strict fibre objects presented over the same map have equal fibre components. -/
theorem mk_injective {C : Type u} [Category.{v} C] {S T : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w', w}} {g : T ⟶ S}
    {x y : F.obj ⟨op (Over.mk g)⟩} (h : mk (F := F) g x = mk (F := F) g y) :
    x = y := by
  obtain ⟨-, hfiber⟩ := mk_eq_iff.mp h
  exact eq_of_heq hfiber

end HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
