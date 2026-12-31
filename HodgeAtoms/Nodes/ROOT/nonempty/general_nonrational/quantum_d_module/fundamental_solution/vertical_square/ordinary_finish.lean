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

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.target_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.cube_coherence
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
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

theorem verticalOrdinaryFinish {S B Y : Scheme.{0}} (b₀ : B ⟶ S)
    {M N D' : StackOver S} (BB CC : StackOver B) (C₁ : StackInGroupoids.{0})
    (k : StackOver.Hom N M) (p : StackOver.Hom M D') (q₁ : St[C₁] ⟶ St[D'.X])
    (hw : (k.left.vcomp p.left).vcomp D'.toBase = N.toBase)
    (pp : St[N.X] ⟶ St[BB.X]) (qq : St[CC.X] ⟶ St[BB.X])
    (b : St[BB.X] ⟶ St[schemeStack B]) (h : St[CC.X] ⟶ St[schemeStack B])
    (hb₂ : b = BB.toBase) (hqqb : qq ≫ BB.toBase = CC.toBase)
    (hv : Nonempty (qq ≫ b ≅ h))
    (t : St[C₁] ⟶ St[schemeStack S])
    (G : St[twoFibreProductStack p.left q₁] ⟶ St[schemeStack Y])
    (F : St[twoFibreProductStack pp qq] ⟶ St[schemeStack Y])
    (heval : ∃ (i : StackInGroupoids.Hom BB.X D'.X) (j : StackInGroupoids.Hom CC.X C₁)
        (z : Cell(N.X, D'.X; k.left ≫ p.left, pp ≫ i)) (d : Cell(CC.X, D'.X; j ≫ q₁, qq ≫ i)),
      IsRepresentableWith (HoldsViaSome @Smooth) i ∧
      IsTwoCartesian i BB.toBase D'.toBase (schemeStackMap b₀) ∧
      Nonempty (Cell(BB.X, schemeStack S; i ≫ D'.toBase, BB.toBase ≫ schemeStackMap b₀)) ∧
      Nonempty (Cell(CC.X, schemeStack S; j ≫ t, CC.toBase ≫ schemeStackMap b₀)) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (squareComparison fib[j,T] fib[qq,T] fib[q₁,T] fib[i,T] cell[d,T]).IsEquivalence) ∧
      Nonempty (Cell(twoFibreProductStack pp qq, schemeStack Y;
        twoFiberProductCubeMap p.left q₁ pp qq k.left j i z d ≫ G, F))) :
    let C := StackOver.mk BB.X (b.vcomp (schemeStackMap b₀))
    let U := twoFibreProductStack pp qq
    let r : St[U] ⟶ St[N.X] := TauCeti.Stack.twoFiberProduct.fst pp qq
    let ρ₂ : St[U] ⟶ St[CC.X] := TauCeti.Stack.twoFiberProduct.snd pp qq
    let ec₂ := twoFibreProductComm pp qq
    let q : StackOver.Hom N D' := Over.homMk (k.left.vcomp p.left) hw
    ∃ (π : StackOver.Hom C D')
              (_ : IsRepresentableWith (HoldsViaSome @Smooth) π.left)
              (_ : IsTwoCartesian π.left BB.toBase D'.toBase (schemeStackMap b₀))
              (e : (𝟙 St[N.X] ≫ q.left : St[N.X] ⟶ St[D'.X]) ≅ pp ≫ π.left)
              (ρ₁ : St[U] ⟶ St[C₁])
              (ec₁ : (r ≫ q.left : St[U] ⟶ St[D'.X]) ≅ ρ₁ ≫ q₁)
    (θ : St[U] ⟶ St[twoFibreProductStack p.left q₁])
    (sq : TwoCartesianSquareAt (Y := St[U]) (TauCeti.Stack.twoFiberProduct.fst p.left q₁) k.left θ r)
    (eρ : (θ ≫ TauCeti.Stack.twoFiberProduct.snd p.left q₁ : St[U] ⟶ St[C₁]) ≅ ρ₁)
    (comm : Bicategory.whiskerRightIso (cartesianSquareCell sq) p.left ≪≫
        Bicategory.associator r k.left p.left ≪≫ ec₁ =
      Bicategory.associator θ (TauCeti.Stack.twoFiberProduct.fst p.left q₁) p.left ≪≫
        Bicategory.whiskerLeftIso θ (twoFibreProductComm p.left q₁) ≪≫
        (Bicategory.associator θ (TauCeti.Stack.twoFiberProduct.snd p.left q₁) q₁).symm ≪≫
        Bicategory.whiskerRightIso eρ q₁)
    (eF : (θ ≫ G : St[U] ⟶ St[schemeStack Y]) ≅ F)
              (j : St[CC.X] ⟶ St[C₁]) (dc : 𝟙 St[U] ≫ ρ₁ ≅ ρ₂ ≫ j)
              (βc : (qq ≫ π.left : St[CC.X] ⟶ St[D'.X]) ≅ j ≫ q₁) (δ : (h ≫ schemeStackMap b₀ : St[CC.X] ⟶ St[schemeStack S]) ≅ j ≫ t),
    Bicategory.whiskerRightIso (Bicategory.rightUnitor r ≪≫ (Bicategory.leftUnitor r).symm) q.left ≪≫
        ((Bicategory.associator (𝟙 St[U]) r q.left) ≪≫ Bicategory.whiskerLeftIso (𝟙 St[U]) ec₁ ≪≫
          (Bicategory.associator (𝟙 St[U]) ρ₁ q₁).symm ≪≫ Bicategory.whiskerRightIso dc q₁ ≪≫ Bicategory.associator ρ₂ j q₁) =
      ((Bicategory.associator r (𝟙 St[N.X]) q.left) ≪≫ Bicategory.whiskerLeftIso r e ≪≫
        (Bicategory.associator r pp π.left).symm ≪≫ Bicategory.whiskerRightIso ec₂ π.left ≪≫ Bicategory.associator ρ₂ qq π.left) ≪≫
        Bicategory.whiskerLeftIso ρ₂ βc := by
  intro C U r ρ₂ ec₂ q
  refine heval.elim fun i hh => hh.elim fun j hh => hh.elim fun z hh => hh.elim fun d' hlast => ?_
  obtain ⟨hs, hcart, ⟨is⟩, ⟨jt⟩, hd, ⟨eF⟩⟩ := hlast
  have hi' : i.vcomp D'.toBase = C.toBase := by
    change i.vcomp D'.toBase = b.vcomp (schemeStackMap b₀)
    rw [hb₂]
    exact hom_schemeStack_eq_of_iso (X := BB.X) is
  let π : StackOver.Hom C D' := Over.homMk i hi'
  have δ : (h ≫ schemeStackMap b₀ : St[CC.X] ⟶ St[schemeStack S]) ≅ j ≫ t := by
    have hq : qq ≫ b = CC.toBase := by rw [hb₂]; exact hqqb
    exact Bicategory.whiskerRightIso ((Classical.choice hv).symm ≪≫ eqToIso hq) _ ≪≫ jt.symm
  obtain ⟨sq, eρ, ec₁, comm, final⟩ := verticalCubeCoherence
    (M₁ := M.X) (B₁ := D'.X) (B₂ := BB.X) (C₁ := C₁) (C₂ := CC.X) (M₂ := N.X)
    p.left q₁ pp qq k.left j i z d' hd
  exact ⟨π, hs, hcart, Bicategory.leftUnitor _ ≪≫ z, ρ₂ ≫ j, ec₁,
    twoFiberProductCubeMap p.left q₁ pp qq k.left j i z d', sq, eρ, comm,
    eF, j, Bicategory.leftUnitor _, d'.symm, δ, final⟩

end HodgeAtoms.Stack
