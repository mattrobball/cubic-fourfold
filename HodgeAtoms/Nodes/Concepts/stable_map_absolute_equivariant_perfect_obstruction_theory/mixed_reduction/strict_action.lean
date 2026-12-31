module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap.IsNodalPasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.pasted_square_at
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local infixr:80 " ≫ₛ " => @CategoryStruct.comp SchPseudofunctor _ _ _ _
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p


local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The action square and the chart square paste to the same rectangle when
the comparison on curves lies over the specified comparison on bases. -/
theorem strictNodalActionPaste
    {D R V P C X W B : StackInGroupoids.{u}}
    {g : StackInGroupoids.Hom C X} {p : StackInGroupoids.Hom P X}
    {l : StackInGroupoids.Hom V C} {u : StackInGroupoids.Hom V P}
    {i' : StackInGroupoids.Hom D V} {b : StackInGroupoids.Hom R P}
    {r : StackInGroupoids.Hom D R} {t : StackInGroupoids.Hom D W}
    {sm : StackInGroupoids.Hom W C} {v : StackInGroupoids.Hom W B}
    {s : StackInGroupoids.Hom B X} {d : StackInGroupoids.Hom R B}
    (sqC : Square[V.toSchPseudofunctor; l, u; g, p])
    (sb : Square[D.toSchPseudofunctor; i', r; u, b])
    (st : Square[D.toSchPseudofunctor; t, r; v, d])
    (sqSm : Square[W.toSchPseudofunctor; sm, v; g, s])
    (eC : l ≫ₛ g = u ≫ₛ p) (eb : i' ≫ₛ u = r ≫ₛ b)
    (et : t ≫ₛ v = r ≫ₛ d) (em : sm ≫ₛ g = v ≫ₛ s)
    (hC : cartesianSquareCell sqC = eqToIso eC)
    (hb : cartesianSquareCell sb = eqToIso eb)
    (ht : cartesianSquareCell st = eqToIso et)
    (hm : cartesianSquareCell sqSm = eqToIso em)
    (b₁ : Cell[D,C; i' ≫ₛ l, t ≫ₛ sm]) (L : Cell[R,X; b ≫ₛ p, d ≫ₛ s])
    (h₀ : (i' ≫ₛ l) ≫ₛ g = r ≫ₛ b ≫ₛ p) (h₁ : r ≫ₛ d ≫ₛ s = (t ≫ₛ sm) ≫ₛ g)
    (h : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b₁ g =
      eqToIso h₀ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r L ≪≫ eqToIso h₁) :
    ∃ N : Square[D.toSchPseudofunctor; t.vcomp sm, r; g, d.vcomp s],
      IsNodalPasting sqC sb N b₁ L ∧ IsNodalPasting sqSm st N (Iso.refl _) (Iso.refl _) := by
  obtain ⟨N, hN⟩ := exists_pastedSquareAt sqSm st
  have hn : cartesianSquareCell N = eqToIso h₁.symm := by
    rw [hN, hm, ht]
    exact pastedCell_eqToIso em et h₁.symm
  refine ⟨N, ?_, ?_⟩
  · apply isNodalPasting_of_eq
    rw [hn, hC, hb, h]
    erw [pastedCell_eqToIso eC eb h₀]
    apply Iso.ext
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  · apply isNodalPasting_of_eq
    rw [hN]
    erw [whiskerRightIso_eqToIso (rfl : t ≫ₛ sm = t ≫ₛ sm) g,
      whiskerLeftIso_eqToIso r (rfl : d ≫ₛ s = d ≫ₛ s)]
    apply Iso.ext
    simp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp, Category.comp_id]

end HodgeAtoms
