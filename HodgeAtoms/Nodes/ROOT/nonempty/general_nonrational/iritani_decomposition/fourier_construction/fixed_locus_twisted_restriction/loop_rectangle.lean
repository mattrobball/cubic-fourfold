module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_cancel_atlas
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_cover_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- After pulling an atlas back along the projection square, the outer
rectangle presents the fibre product for the original source map. -/
theorem bigJFixed_loop_rectangle {U E Z X Y : StackInGroupoids.{0}}
    {r : St U ⟶ St E} {m : St Z ⟶ St E} {p : St E ⟶ St X}
    {q : St Z ⟶ St Y} {g : St Y ⟶ St X} {a : St U ⟶ St X}
    (e : r ≫ p ≅ a) {c : m ≫ p ≅ q ≫ g}
    (hc : IsTwoCartesianWithCell p g m q c) :
    let k := TauCeti.Stack.twoFiberProduct.fst.{1,0} r m
    let t := TauCeti.Stack.twoFiberProduct.snd.{1,0} r m
    let d := whiskerLeftIso k e.symm ≪≫ (α_ k r p).symm ≪≫
      whiskerRightIso (twoFibreProductComm r m) p ≪≫ (α_ t m p) ≪≫
      whiskerLeftIso t c ≪≫ (α_ t q g).symm
    ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{1,0} g a (t ≫ q) k d.symm).app T).toFunctor.IsEquivalence := by
  intro k t d T
  have h₁ : IsTwoCartesianWithCell (F' := twoFibreProductStack r m) r m k t
      (twoFibreProductComm r m) := IsTwoCartesianWithCell.of_square
        (stackTwoFibreProductCartesianSquare r m) rfl HEq.rfl HEq.rfl HEq.rfl
  have hd := isTwoCartesianWithCell_paste h₁ hc e.symm d (by
    intro V x
    simp [d, cellAt]; rw [Category.id_comp]; rfl)
  obtain ⟨⟨_,_,_,A,k',l',d',hd'⟩,ha,hk,hl,he⟩ := hd.exists_square
  change A = St (twoFibreProductStack r m) at ha
  subst A
  have hk₁ : k' = k := eq_of_heq hk
  subst k'
  have hl₁ : l' = t ≫ q := eq_of_heq hl
  subst l'
  have he₁ : d' = d := eq_of_heq he
  subst d'
  obtain ⟨⟨_,_,_,B,u,v,b,hb⟩,hB,hu,hv,h⟩ := twoCartesianSquare_swap_exact
    (right := a) (bottom := g) (⟨U.isGroupoid,X.isGroupoid,Y.isGroupoid,
    St (twoFibreProductStack r m),k,t ≫ q,d,hd'⟩)
  change B = St (twoFibreProductStack r m) at hB
  subst B
  have hu₁ : u = t ≫ q := eq_of_heq hu
  subst u
  have hv₁ : v = k := eq_of_heq hv
  subst v
  have hb₁ : b = d.symm := eq_of_heq h
  subst b
  have hEq := hb T.as
  have hi : Pseudofunctor.StrongTrans.isoApp d.symm T =
      Iso.mk (d.inv.as.app T) (d.hom.as.app T)
        (congrArg (fun w => w.as.app T) d.inv_hom_id)
        (congrArg (fun w => w.as.app T) d.hom_inv_id) := by
    apply Iso.ext
    exact Pseudofunctor.StrongTrans.isoApp_hom _ _
  cases T
  dsimp only at hEq
  erw [hi] at hEq
  exact hEq

end HodgeAtoms.Stack
