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

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
set_option backward.isDefEq.respectTransparency false

/-- Passing from the prestable square to its two atlas pullbacks
preserves the Cartesian square over the map of base charts. -/
theorem bigJFixed_chart_cartesian {P S D C V U : StackInGroupoids.{0}}
    {w : St[P] ⟶ St[S]} {p : St[P] ⟶ St[D]} {γ : St[D] ⟶ St[C]} {h : St[S] ⟶ St[C]}
    {e : w ≫ h ≅ p ≫ γ} (hc : IsTwoCartesianWithCell h γ w p e)
    (a : St[V] ⟶ St[S]) (b : St[U] ⟶ St[C]) (j : St[V] ⟶ St[U]) (c : j ≫ b ≅ a ≫ h) :
    let x := TauCeti.Stack.twoFiberProduct.fst.{1,0} w a
    let y := TauCeti.Stack.twoFiberProduct.snd.{1,0} w a
    let d := whiskerLeftIso y c ≪≫ (α_ y a h).symm ≪≫
      whiskerRightIso (twoFibreProductComm w a).symm h ≪≫ (α_ x w h) ≪≫
      whiskerLeftIso x e ≪≫ (α_ x p γ).symm
    let m := TauCeti.Stack.twoFiberProduct.lift.{1,0} γ b (x ≫ p) (y ≫ j)
      (d.symm ≪≫ (α_ y j b).symm)
    @IsTwoCartesian (twoFibreProductStack w a) V (twoFibreProductStack γ b) U y m j (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ b) := by
  intro x y d m
  obtain ⟨Z,hZ,hx,hy,he⟩ := twoCartesianSquare_swap_exact (stackTwoFibreProductCartesianSquare w a)
  have h₁ : IsTwoCartesianWithCell (F' := twoFibreProductStack w a) a w y x (twoFibreProductComm w a).symm :=
    IsTwoCartesianWithCell.of_square Z hZ hx hy he
  have hd := isTwoCartesianWithCell_paste h₁ hc c d (by
    intro t z
    simp [d, cellAt]; rw [Category.id_comp])
  let l := TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} γ b (x ≫ p) (y ≫ j)
    (d.symm ≪≫ (α_ y j b).symm)
  let r := TauCeti.Stack.twoFiberProduct.liftCompSnd.{1,0} γ b (x ≫ p) (y ≫ j)
    (d.symm ≪≫ (α_ y j b).symm)
  refine forgettingCancelAtlasSquare (A := twoFibreProductStack w a) (B := twoFibreProductStack γ b) y m j (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ b) (TauCeti.Stack.twoFiberProduct.fst.{1,0} γ b) b γ r.symm
    (twoFibreProductComm γ b).symm (d ≪≫ whiskerRightIso l.symm γ) ?_ ?_ ?_
  · obtain ⟨⟨_,_,_,A,k,u,δ,hδ⟩,ha,hk,hu,hδ'⟩ :=
      twoCartesianSquare_swap_exact (stackTwoFibreProductCartesianSquare γ b)
    change A = St[twoFibreProductStack γ b] at ha
    subst A
    cases eq_of_heq hk
    cases eq_of_heq hu
    cases eq_of_heq hδ'
    exact fun t => hδ t.as
  · obtain ⟨⟨_,_,_,A,k,u,δ,hδ⟩,ha,hk,hu,hδ'⟩ := hd.exists_square
    change A = St[twoFibreProductStack w a] at ha
    subst A
    have hk1 : k = y := eq_of_heq hk
    subst k
    have hu1 : u = x ≫ p := eq_of_heq hu
    subst u
    have hd1 : δ = d := eq_of_heq hδ'
    subst δ
    intro t
    have hcell : Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (d ≪≫ whiskerRightIso l.symm γ) t) =
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d t) := by
      ext z
      simp
      change (d.hom.as.app t).toNatTrans.app z ≫ (γ.app t).toFunctor.map (𝟙 _) = _
      exact (congrArg (fun r => (d.hom.as.app t).toNatTrans.app z ≫ r) ((γ.app t).toFunctor.map_id _)).trans (Category.comp_id _)
    rw [hcell]
    exact hδ t.as
  · intro t z
    simp [l,r,m]
    change (d.hom.as.app t).toNatTrans.app z ≫ (γ.app t).toFunctor.map (𝟙 _) =
      (b.app t).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ (d.hom.as.app t).toNatTrans.app z
    simp
    exact Category.comp_id _

end HodgeAtoms.Stack
