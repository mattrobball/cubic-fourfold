module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_change_of_first_factor_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The base change of `u : X ⟶ Y` over `Z` along `c : B ⟶ Z` forms a 2-Cartesian square with the
first projections and `u`, and lies over `B`. -/
theorem StackOver.twoFibreProductBaseChange_isTwoCartesian {T : Scheme.{u}}
    {X Y Z B : StackOver T}
    (qX : StackOver.Hom X Z) (qY : StackOver.Hom Y Z) (c : StackOver.Hom B Z)
    (u : StackOver.Hom X Y)
    (θf : @Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) _
      ((u.left : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≫
        (qY.left : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor))
      (qX.left : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)) :
    let m := StackOver.twoFibreProductBaseChange qX qY c u θf
    IsTwoCartesian m.left (StackOver.twoFibreProductFst qX c).left
        (StackOver.twoFibreProductFst qY c).left u.left ∧
      ∃ e : Pseudofunctor.StrongTrans.Modification
          (m.left.vcomp (StackOver.twoFibreProductSnd qY c).left)
          (StackOver.twoFibreProductSnd qX c).left,
        ∀ U, IsIso (e.app U) := by
  intro m
  let qXL : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := qX.left
  let cL : B.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := c.left
  let uL : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := u.left
  let π : (StackOver.twoFibreProduct qX c).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL cL
  let g : StackOver.Hom (StackOver.twoFibreProduct qX c) Y :=
    StackOver.Hom.mk' (π ≫ uL) (fun V x => u.str_app V ((π.app ⟨Opposite.op V⟩).toFunctor.obj x))
  let E := StackOver.twoFibreProductLiftWithCells qY c g (StackOver.twoFibreProductSnd qX c)
    ((α_ π uL qY.left) ≪≫ Bicategory.whiskerLeftIso π θf ≪≫
      twoFibreProductComm.{u, u + 1} qXL cL)
  have hm : m = E.1 := by rfl
  rw [hm]
  refine ⟨?_, E.2.2.hom.as, fun U =>
    ⟨⟨E.2.2.inv.as.app U, congrArg (fun m => m.as.app U) E.2.2.hom_inv_id,
      congrArg (fun m => m.as.app U) E.2.2.inv_hom_id⟩⟩⟩
  exact twoFibreProduct_changeOfFirstFactor_isTwoCartesian qX.left qY.left c.left u.left θf
    E.1.left E.2.1 E.2.2 (StackOver.twoFibreProductLiftWithCells_comm qY c g _ _)

end HodgeAtoms.Stack
