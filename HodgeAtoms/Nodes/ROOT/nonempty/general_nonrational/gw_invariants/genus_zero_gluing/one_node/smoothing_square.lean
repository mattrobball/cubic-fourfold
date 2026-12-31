module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

/-! # Two families pulled back from the same curves -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "pf(" X ")" => StackInGroupoids.toSchPseudofunctor X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- **Two families pulled back from the same curves.** Let `U₁ ⟶ M₁` be the pullback of `C₁ ⟶ B₁` and
`U₂ ⟶ M₂` the pullback of `C₂ ⟶ B₂`, and let `C₁ ⟶ B₁` be the pullback of `C₂ ⟶ B₂`. If a map
`g : M₂ ⟶ M₁` commutes with the maps to `B₂`, then `U₁ ⟶ M₁` is the pullback of `C₂ ⟶ B₂`, and `U₂ ⟶ M₂` is
the pullback of `U₁ ⟶ M₁` along `g`, compatibly with the maps to `C₂`. -/
theorem exists_family_square {M₁ U₁ C₁ B₁ M₂ U₂ C₂ B₂ : StackInGroupoids.{0}}
    {π₁ : StackInGroupoids.Hom U₁ M₁} {κ₁ : StackInGroupoids.Hom U₁ C₁} {p₁ : StackInGroupoids.Hom M₁ B₁}
    {q₁ : StackInGroupoids.Hom C₁ B₁} (h₁ : IsTwoCartesian π₁ κ₁ p₁ q₁)
    {π₂ : StackInGroupoids.Hom U₂ M₂} {κ₂ : StackInGroupoids.Hom U₂ C₂} {p₂ : StackInGroupoids.Hom M₂ B₂}
    {q₂ : StackInGroupoids.Hom C₂ B₂} (h₂ : IsTwoCartesian π₂ κ₂ p₂ q₂)
    {t : StackInGroupoids.Hom C₁ C₂} {a : StackInGroupoids.Hom B₁ B₂} (h : IsTwoCartesian t q₁ q₂ a)
    (g : StackInGroupoids.Hom M₂ M₁) (e : Cell(M₂, B₂; g.vcomp (p₁.vcomp a), p₂)) :
    IsTwoCartesian (κ₁.vcomp t) π₁ q₂ (p₁.vcomp a) ∧
      ∃ w : StackInGroupoids.Hom U₂ U₁, IsTwoCartesian w π₂ π₁ g ∧
        Nonempty (Cell(U₂, C₂; w.vcomp (κ₁.vcomp t), κ₂)) := by
  have h' : IsTwoCartesian (κ₁.vcomp t) π₁ q₂ (p₁.vcomp a) :=
    isTwoCartesian_paste_left h (isTwoCartesian_swap h₁) rfl rfl
  exact ⟨h', exists_isTwoCartesian_of_paste h' e (isTwoCartesian_swap h₂)⟩

/-- In a 2-Cartesian square over a stack with a map to a scheme, the two maps from the apex to the scheme are
equal. -/
theorem IsTwoCartesian.comp_base_eq {A B C D : StackInGroupoids.{0}} {S : Scheme.{0}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) (b : StackInGroupoids.Hom D (schemeStack S))
    {c : StackInGroupoids.Hom C (schemeStack S)} (hc : bottom.vcomp b = c) :
    top.vcomp (right.vcomp b) = left.vcomp c := by
  subst hc
  obtain ⟨e⟩ := h.twoCell
  let top' : pf(A) ⟶ pf(B) := top
  let left' : pf(A) ⟶ pf(C) := left
  let right' : pf(B) ⟶ pf(D) := right
  let bottom' : pf(C) ⟶ pf(D) := bottom
  let b' : pf(D) ⟶ pf(schemeStack S) := b
  let e' : top' ≫ right' ≅ left' ≫ bottom' := e
  exact hom_schemeStack_eq_of_iso
    ((Bicategory.associator top' right' b').symm ≪≫ Bicategory.whiskerRightIso e' b' ≪≫
      Bicategory.associator left' bottom' b')

/-- Let `B₁` and `B₂` be the products of a stack `P` and a scheme `S`, and `a : B₁ ⟶ B₂` a map over both
factors. Two maps `p₂ : M₂ ⟶ B₂` and `M₂ ⟶ M₁ ⟶ B₁ ⟶ B₂` are isomorphic if they are so after composition with the
maps to `P` and to `S`. -/
theorem nonempty_base_cell {M₁ M₂ B₁ B₂ P : SchPseudofunctor.{0}} {S : Scheme.{0}}
    (g : M₂ ⟶ M₁) (p₁ : M₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂) (a : B₁ ⟶ B₂) {b₁ : B₁ ⟶ P} {b₂ : B₂ ⟶ P}
    {s₁ : B₁ ⟶ pf(schemeStack S)} {s₂ : B₂ ⟶ pf(schemeStack S)}
    (h : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (Functor.prod' (b₂.app T).toFunctor (s₂.app T).toFunctor).IsEquivalence)
    (eb : a ≫ b₂ ≅ b₁) (es : a ≫ s₂ ≅ s₁) (ec : p₂ ≫ b₂ ≅ g ≫ p₁ ≫ b₁) (ed : p₂ ≫ s₂ ≅ g ≫ p₁ ≫ s₁) :
    Nonempty (g ≫ p₁ ≫ a ≅ p₂) := by
  have c : ∀ {Z : SchPseudofunctor.{0}} (r : B₂ ⟶ Z), (g ≫ p₁ ≫ a) ≫ r ≅ g ≫ p₁ ≫ a ≫ r := fun r =>
    Bicategory.associator g (p₁ ≫ a) r ≪≫ Bicategory.whiskerLeftIso g (Bicategory.associator p₁ a r)
  obtain ⟨e, -⟩ := exists_iso_of_product_over_scheme b₂ s₂ h (g ≫ p₁ ≫ a) p₂
    (c b₂ ≪≫ Bicategory.whiskerLeftIso g (Bicategory.whiskerLeftIso p₁ eb) ≪≫ ec.symm)
    ⟨c s₂ ≪≫ Bicategory.whiskerLeftIso g (Bicategory.whiskerLeftIso p₁ es) ≪≫ ed.symm⟩
  exact ⟨e⟩

end HodgeAtoms.Stack
