module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.square_mk.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.strict_curve.api

public noncomputable section

open CategoryTheory Bicategory TauCeti.Stack.twoFiberProduct
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Changing the left factor by an equivalence gives a Cartesian square
with the chosen pasted cell and an unchanged right projection. -/
theorem absoluteCurve_equiv_cartesian
    {M M' C B : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (g : StackInGroupoids.Hom M' M)
    (hg : ∀ T, (g.app T).toFunctor.IsEquivalence) :
    let π := fst.{u+1,u} p q
    let π' := fst.{u+1,u} (g.vcomp p) q
    let ρ := snd.{u+1,u} p q
    let ρ' := snd.{u+1,u} (g.vcomp p) q
    ∃ (c : TauCeti.Stack.twoFiberProduct.{u+1,u} (g.vcomp p) q ⟶
        TauCeti.Stack.twoFiberProduct.{u+1,u} p q)
      (sq : TwoCartesianSquareAt π g c π'),
      (∀ T, (c.app T).toFunctor.IsEquivalence) ∧ c ≫ ρ = ρ' ∧
      HEq ((Pseudofunctor.StrongTrans.associator π' g p).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq).symm p ≪≫
        Pseudofunctor.StrongTrans.associator c π p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) c (twoFibreProductComm.{u,u+1} p q) ≪≫
        (Pseudofunctor.StrongTrans.associator c ρ q).symm) (twoFibreProductComm.{u,u+1} (g.vcomp p) q) := by
  intro π π' ρ ρ'
  obtain ⟨c, d, hc, hr, he⟩ := twoFiberProduct_left_strict p q g hg
  have hsq := isTwoCartesianWithCell_of_isFiberwiseEquiv
    (F := twoFibreProductStack p q) (X := M) (X' := M')
    (F' := twoFibreProductStack (g.vcomp p) q) (i := π) (f := g) (g := c) (i' := π') (c := d)
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => hc ⟨Opposite.op T⟩)
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => hg ⟨Opposite.op T⟩)
  obtain ⟨s, ha, hf, hs, hd⟩ := hsq.exists_square
  let sq : TwoCartesianSquareAt π g c π' := TwoCartesianSquareAt.mk s ha hf hs
  have hh : sq.square = s := TwoCartesianSquareAt.square_mk s ha hf hs
  have hscomm : HEq sq.square.comm d := by rw [hh]; exact hd
  have hcell : cartesianSquareCell sq = d :=
    (cartesianSquareCell_eq_comm sq).trans (eq_of_heq (sq.comm_heq.trans hscomm))
  refine ⟨c, sq, hc, hr, ?_⟩
  rw [hcell]
  exact he

end HodgeAtoms.Stack
