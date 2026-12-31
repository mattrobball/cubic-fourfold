module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.slice_equality
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product

/-! # Extensions of maps over a scheme lie over the scheme -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "res[" S "," G "]" =>
  Pseudofunctor.comp (Functor.toPseudofunctor (Functor.op (Over.forget S))) G
local notation "res₁[" S "," f "]" =>
  Pseudofunctor.whiskerLeft (Functor.toPseudofunctor (Functor.op (Over.forget S))) f

/-- A map between the extensions of `F` and `G` to all schemes which restricts, up to isomorphism,
to a map `F ⟶ G` over `S` commutes with the structure maps to `S`, up to isomorphism. -/
theorem nonempty_comp_sliceToBase_iso {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ res[S,sliceExtension F]} (hi : IsSliceInclusion.{1, 0, 0, 1} F i)
    {j : G ⟶ res[S,sliceExtension G]} (hj : IsSliceInclusion.{1, 0, 0, 1} G j) (p₀ : F ⟶ G)
    (p : sliceExtension F ⟶ sliceExtension G) (ip : Nonempty (i ≫ res₁[S,p] ≅ p₀ ≫ j)) :
    Nonempty (p ≫ sliceToBase G ≅ sliceToBase F) := by
  obtain ⟨ip⟩ := ip
  obtain ⟨e⟩ := nonempty_iso_of_sliceInclusion_restriction hi (g₁ := p) (g₂ := sliceExtensionMap p₀)
    ⟨ip ≪≫ eqToIso (sliceExtensionMap_comp_inclusion hi hj p₀).symm⟩
  exact ⟨whiskerRightIso e (sliceToBase G) ≪≫
    eqToIso (sliceExtensionMap_comp_sliceToBase p₀)⟩

end HodgeAtoms.Stack
