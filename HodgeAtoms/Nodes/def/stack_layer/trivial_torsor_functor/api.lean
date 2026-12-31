module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import all HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization

/-! # Torsors with a section and the functor of trivial torsors -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

omit [IsAffineHom G.X.hom] in
/-- A torsor over `U` with a section is isomorphic over `U` to the value at `U` of the functor of
trivial torsors. -/
@[blueprint "trivial_torsor_functor_iso_of_section"]
theorem trivialTorsorFunctor_iso_of_section {U : Over S}
    (Q : QuotientStackObj G.X (Over.mk (𝟙 S)) U) (s : U ⟶ Q.E) (hs : s ≫ Q.π = 𝟙 U) :
    ∃ e : (trivialTorsorFunctor G).obj U ≅ ⟨U, Q⟩,
      ∃ h, (Pseudofunctor.CoGrothendieck.forget _).map e.hom = eqToHom h := by
  let R : QuotientStackObj G.X (Over.mk (𝟙 S)) U := unitTrivialObj G U
  let _ := Q.isTorsor
  let m : R ⟶ Q :=
    { u := (fppfTorsorSectionTrivializationIso Q.π s hs).hom
      overT := fppfTorsorSectionTrivializationIso_hom_over Q.π s hs
      isIso := inferInstance
      equivariant := fppfTorsorSectionTrivializationIso_isModHom Q.π s hs
      commutes := Over.mkIdTerminal.hom_ext _ _ }
  have : IsIso m := IsGroupoid.all_isIso m
  exact ⟨(Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) U).mapIso
    (show (show (quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨op U⟩ from R) ≅ Q from asIso m), rfl, rfl⟩

end HodgeAtoms.Stack
