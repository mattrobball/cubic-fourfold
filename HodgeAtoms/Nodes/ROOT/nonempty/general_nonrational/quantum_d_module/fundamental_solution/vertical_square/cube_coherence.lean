module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.equivalence
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonProjections
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.cartesian
import HodgeAtoms.Nodes.def.stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.cube_left

public section

open CategoryTheory Limits Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison squareComparison_proj)
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

theorem verticalCubeCoherence {M₁ M₂ C₁ C₂ B₁ B₂ : StackInGroupoids.{0}}
    (p₁ : St[M₁] ⟶ St[B₁]) (q₁ : St[C₁] ⟶ St[B₁])
    (p₂ : St[M₂] ⟶ St[B₂]) (q₂ : St[C₂] ⟶ St[B₂])
    (m : St[M₂] ⟶ St[M₁])
    (c : St[C₂] ⟶ St[C₁])
    (b : St[B₂] ⟶ St[B₁])
    (e : Cell(M₂, B₁; m ≫ p₁, p₂ ≫ b)) (d : Cell(C₂, B₁; c ≫ q₁, q₂ ≫ b))
    (hd : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[c,T] fib[q₂,T] fib[q₁,T] fib[b,T] cell[d,T]).IsEquivalence) :
    let θ : St[twoFibreProductStack p₂ q₂] ⟶ St[twoFibreProductStack p₁ q₁] :=
      twoFiberProductCubeMap p₁ q₁ p₂ q₂ m c b e d
    let U := twoFibreProductStack p₂ q₂
    let r : St[U] ⟶ St[M₂] := TauCeti.Stack.twoFiberProduct.fst p₂ q₂
    let ρ : St[U] ⟶ St[C₂] := TauCeti.Stack.twoFiberProduct.snd p₂ q₂
    let ec := twoFibreProductComm p₂ q₂
    let q : St[M₂] ⟶ St[B₁] := m ≫ p₁
    ∃ (sq : TwoCartesianSquareAt (Y := St[U]) (TauCeti.Stack.twoFiberProduct.fst p₁ q₁) m θ r)
      (eρ : (θ ≫ TauCeti.Stack.twoFiberProduct.snd p₁ q₁ : St[U] ⟶ St[C₁]) ≅ ρ ≫ c)
      (w : (r ≫ q : St[U] ⟶ St[B₁]) ≅ (ρ ≫ c) ≫ q₁),
      whiskerRightIso (cartesianSquareCell sq) p₁ ≪≫ associator r m p₁ ≪≫ w =
        associator θ (TauCeti.Stack.twoFiberProduct.fst p₁ q₁) p₁ ≪≫
          whiskerLeftIso θ (twoFibreProductComm p₁ q₁) ≪≫
          (associator θ (TauCeti.Stack.twoFiberProduct.snd p₁ q₁) q₁).symm ≪≫
          whiskerRightIso eρ q₁ ∧
      whiskerRightIso (rightUnitor r ≪≫ (leftUnitor r).symm) q ≪≫
        ((associator (𝟙 St[U]) r q) ≪≫ whiskerLeftIso (𝟙 St[U]) w ≪≫
          (associator (𝟙 St[U]) (ρ ≫ c) q₁).symm ≪≫
          whiskerRightIso (leftUnitor (ρ ≫ c)) q₁ ≪≫ associator ρ c q₁) =
        ((associator r (𝟙 St[M₂]) q) ≪≫ whiskerLeftIso r (leftUnitor q ≪≫ e) ≪≫
          (associator r p₂ b).symm ≪≫ whiskerRightIso ec b ≪≫ associator ρ q₂ b) ≪≫
          whiskerLeftIso ρ d.symm := by
  intro θ U r ρ ec q
  obtain ⟨sq, eρ, h⟩ := verticalCubeLeft p₁ q₁ p₂ q₂ m c b e d hd
  let w : (r ≫ q : St[U] ⟶ St[B₁]) ≅ (ρ ≫ c) ≫ q₁ :=
    whiskerLeftIso r e ≪≫ (associator r p₂ b).symm ≪≫ whiskerRightIso ec b ≪≫
      associator ρ q₂ b ≪≫ whiskerLeftIso ρ d.symm ≪≫ (associator ρ c q₁).symm
  refine ⟨sq, eρ, w, ?_, ?_⟩
  · ext T x
    have hx := h T x
    let y := ((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app T).toFunctor.obj x
    have hd' : (d.hom.as.app T).toNatTrans.app y ≫ (d.inv.as.app T).toNatTrans.app y = 𝟙 _ :=
      congrArg (fun t => (t.as.app T).toNatTrans.app y) d.hom_inv_id
    have hh := congrArg (fun t => t ≫ (d.inv.as.app T).toNatTrans.app y) hx
    unfold y at hh hd'
    simp only [Category.assoc, hd'] at hh
    simp [w, ec, r, ρ, θ]
    refine hh.trans ?_
    exact congrArg (fun t => ((twoFibreProductComm p₁ q₁).hom.as.app T).toNatTrans.app
      ((θ.app T).toFunctor.obj x) ≫ t) (Category.comp_id ((q₁.app T).toFunctor.map
        ((eρ.hom.as.app T).toNatTrans.app x)))
  · ext T x
    simp [w, Category.assoc]

end HodgeAtoms.Stack
