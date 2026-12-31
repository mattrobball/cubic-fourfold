module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Unit[" X "]" =>
  SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

/-- A 2-cartesian square of stacks is a base-change square for one of its invertible 2-cells. -/
theorem exists_isObstructionBaseChangeSquare {X X' B B' : StackOver S}
    {p : StackOver.Hom X B} {p' : StackOver.Hom X' B'}
    {g : StackOver.Hom X' X} {f : StackOver.Hom B' B}
    (h : IsTwoCartesian g.left p'.left p.left f.left) :
    ∃ e, IsObstructionBaseChangeSquare p p' g f e := by
  have key : ∀ (P : SchPseudofunctor.{0}) (k : P ⟶ X.X.toSchPseudofunctor)
      (l : P ⟶ B'.X.toSchPseudofunctor) (sq : TwoCartesianSquare p.left f.left),
      sq.apex = P → HEq sq.fst k → HEq sq.snd l →
      ∃ (e : @Iso (P ⟶ B.X.toSchPseudofunctor) _ (k ≫ p.left) (l ≫ f.left))
        (sq : TwoCartesianSquare p.left f.left),
        sq.apex = P ∧ HEq sq.fst k ∧ HEq sq.snd l ∧ HEq sq.comm e := by
    intro P k l sq ha hf hs
    subst ha
    cases eq_of_heq hf
    cases eq_of_heq hs
    exact ⟨sq.comm, sq, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  obtain ⟨sq, ha, hf, hs⟩ := h
  exact key _ _ _ sq ha hf hs

/-- For `p : X ⟶ B`, the square formed by `p × A¹`, `p` and the two projections to `X` and `B` is
2-cartesian, and `p × A¹` lies over `A¹` up to an invertible 2-cell. -/
theorem lineProduct_square {X B : StackOver S} (p : StackOver.Hom X B) :
    (∃ e, IsObstructionBaseChangeSquare p (arrowHomotopyProdMap (K := K) p)
      (arrowHomotopyProdFst (K := K) X) (arrowHomotopyProdFst (K := K) B) e) ∧
    Nonempty (((arrowHomotopyProdMap (K := K) p).left ≫ (arrowHomotopyProdSnd (K := K) B).left :
      (arrowHomotopyProdA1 (K := K) X).X.toSchPseudofunctor ⟶ _) ≅
        (arrowHomotopyProdSnd (K := K) X).left) := by
  obtain ⟨⟨c₁⟩, ⟨c₂⟩⟩ := arrowHomotopyProdMap_cells (K := K) p
  refine ⟨exists_isObstructionBaseChangeSquare ?_, ⟨c₂⟩⟩
  have hX := isTwoCartesian_swap (arrowHomotopyProd_isTwoCartesian (K := K) X)
  have hB := isTwoCartesian_swap (arrowHomotopyProd_isTwoCartesian (K := K) B)
  have hbase : p.left.vcomp B.toBase = X.toBase := CategoryTheory.Over.w p
  have hO : IsTwoCartesian
      ((arrowHomotopyProdMap (K := K) p).left.vcomp (arrowHomotopyProdSnd (K := K) B).left)
      (arrowHomotopyProdFst (K := K) X).left (arrowHomotopyA1Stack (K := K)).toBase X.toBase :=
    isTwoCartesian_of_iso_top_bot c₂.symm (Iso.refl _) hX
  exact isTwoCartesian_swap
    (isTwoCartesian_paste_cancel_scheme S rfl hbase.symm hB hO c₁)

/-- For a `K`-point `i` of the affine line, the fibre of `Y × A¹ ⟶ A¹` over `i` maps to `Y` by a
fibrewise equivalence. -/
theorem lineProduct_fibre (Y : StackOver S)
    (i : StackOver.Hom (arrowHomotopyPtStack (K := K)) (arrowHomotopyA1Stack (K := K))) :
    StackInGroupoids.Hom.IsFiberwiseEquiv
      ((StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i).left.vcomp
        (arrowHomotopyProdFst (K := K) Y).left) := by
  have hW : IsTwoCartesian
      (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i).left
      (StackOver.twoFibreProductSnd (arrowHomotopyProdSnd (K := K) Y) i).left
      (arrowHomotopyProdSnd (K := K) Y).left i.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian _ _
  have hbot : StackInGroupoids.Hom.IsFiberwiseEquiv
      (i.left.vcomp (arrowHomotopyA1Stack (K := K)).toBase) := by
    have hcomm : i.left.vcomp (arrowHomotopyA1Stack (K := K)).toBase =
        (arrowHomotopyPtStack (K := K)).toBase := CategoryTheory.Over.w i
    rw [hcomm]
    exact arrowHomotopyPtStack_toBase_isFiberwiseEquiv
  exact isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom
    (isTwoCartesian_paste_left (arrowHomotopyProd_isTwoCartesian (K := K) Y) hW rfl rfl) hbot

/-- Base change of `p : X ⟶ B` over `T` along `i : T' ⟶ T`: there is a map of 2-fibre products
`X ×_T T' ⟶ B ×_T T'` that makes the square with the first projections 2-cartesian. -/
theorem exists_fibreSquare {X B T' T : StackOver S} (p : StackOver.Hom X B)
    (t : StackOver.Hom B T) (i : StackOver.Hom T' T) :
    let test : StackOver.Hom X T := @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let g := StackOver.twoFibreProductFst test i
    let j := StackOver.twoFibreProductFst t i
    ∃ (p' : StackOver.Hom (StackOver.twoFibreProduct test i) (StackOver.twoFibreProduct t i))
      (e : _), IsObstructionBaseChangeSquare p p' g j e := by
  intro test g j
  exact ⟨StackOver.twoFibreProductBaseChange test t i p (eqToIso rfl),
    exists_isObstructionBaseChangeSquare (isTwoCartesian_swap
      (StackOver.twoFibreProductBaseChange_isTwoCartesian test t i p (eqToIso rfl)).1)⟩

end HodgeAtoms.Stack
