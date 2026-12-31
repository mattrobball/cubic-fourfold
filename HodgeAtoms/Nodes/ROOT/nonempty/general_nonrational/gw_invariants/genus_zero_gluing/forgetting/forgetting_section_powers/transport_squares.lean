module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.markedCotangent_base_square
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
/-- Transfer the two comparison squares along identifications of the bases. -/
theorem slicePresentation_transport_squares
    {S : Scheme.{0}} {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {X Y P D : SchPseudofunctor.{0}}
    (hX : X = sliceExtension F) (hY : Y = sliceExtension G)
    (f : F ⟶ G) (Q : X ⟶ Y) (R : D ⟶ P)
    (π : P ⟶ Y) (δ : D ⟶ X) (a : Y ⟶ P) (b : X ⟶ D)
    (π' : P ⟶ sliceExtension G) (δ' : D ⟶ sliceExtension F)
    (a' : sliceExtension G ⟶ P) (b' : sliceExtension F ⟶ D)
    (hp : HEq π' π) (hd : HEq δ' δ) (ha : HEq a' a) (hb : HEq b' b)
    (hc : IsCoherentSliceComparison hX hY f Q)
    (hs : ∀ Q' : sliceExtension F ⟶ sliceExtension G,
      IsCoherentSliceComparison rfl rfl f Q' →
        Nonempty (R ≫ π' ≅ δ' ≫ Q') ∧ Nonempty (b' ≫ R ≅ Q' ≫ a')) :
    Nonempty (R ≫ π ≅ δ ≫ Q) ∧ Nonempty (b ≫ R ≅ Q ≫ a) := by
  subst X Y
  cases hp
  cases hd
  cases ha
  cases hb
  exact hs Q hc

end HodgeAtoms.Stack
