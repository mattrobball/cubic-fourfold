module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgetting_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgetting_square_over

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem forgettingCone_of_realizations
    {S : Scheme.{0}} {B C : StackOver S}
    (F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (hF : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨T⟩))
    (hGS : G.IsStack (Scheme.fppfTopology.over S))
    (q : F ⟶ G) (eFirst : F.comp catULift.{1} ⟶ U) (π₀ : U ⟶ G.comp catULift.{1})
    (he : ∀ T : LocallyDiscrete (Over S)ᵒᵖ, (eFirst.app T).toFunctor.IsEquivalence) :
    let N := StackOver.ofSlice F hF hFS
    let M := StackOver.ofSlice G hG hGS
    ∀ (g : StackOver.Hom N M)
      (p : StackInGroupoids.Hom M.X B.X) (π : StackInGroupoids.Hom C.X B.X),
    Nonempty ((p ≫ B.toBase : M.X.toSchPseudofunctor ⟶
        (schemeStack S).toSchPseudofunctor) ≅ M.toBase) →
    Nonempty ((π ≫ B.toBase : C.X.toSchPseudofunctor ⟶
        (schemeStack S).toSchPseudofunctor) ≅ C.toBase) →
    (eFirst ≫ π₀ ≅ liftStrongTrans.{1} q) →
    IsCoherentSliceComparison rfl rfl q g.left →
    let V := TauCeti.Stack.twoFiberProduct p π
    let fst := TauCeti.Stack.twoFiberProduct.fst p π
    let snd := TauCeti.Stack.twoFiberProduct.snd p π
    let A := (Over.forget S).op.toPseudofunctor
    ∀ (inc : F ⟶ A.comp (sliceExtension F)) (iG : G ⟶ A.comp (sliceExtension G))
      (iU : U ⟶ A.comp (sliceExtension U)) (E : sliceExtension U ⟶ V.comp catULift.{1})
      (eπ : ∀ T, (iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} fst)).app T ≅
        (π₀ ≫ liftStrongTrans.{1} iG).app T),
      IsSliceInclusion.{1, 0, 0, 1} F inc →
      IsSliceInclusion.{1, 0, 0, 1} G iG →
      IsSliceInclusion.{1, 0, 1, 1} U iU →
      (∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence) →
      (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
        U.map f ◁ (eπ b).hom ≫ ((π₀ ≫ liftStrongTrans.{1} iG).naturality f).hom =
          ((iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} fst)).naturality f).hom ≫
            (eπ a).hom ▷ ((A.comp (sliceExtension G)).comp catULift.{1}).map f) →
      ∃ (d : StackOver.Hom N C)
        (e : (g.left ≫ p : N.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ d.left ≫ π)
        (square : TwoCartesianSquare p π)
        (k : N.X.toSchPseudofunctor ⟶ V)
        (l : k ≫ fst ≅ g.left) (r : k ≫ snd ≅ d.left),
        l.hom ▷ p ≫ e.hom = (α_ k fst p).hom ≫ k ◁ (twoFibreProductComm p π).hom ≫
          (α_ k snd π).inv ≫ r.hom ▷ π ∧
        Nonempty (liftStrongTrans.{1} (inc ≫ A.whiskerLeft
          (𝟙 (sliceExtension F) ≫ k)) ≫
          eqToHom (pseudofunctor_comp_assoc A V catULift.{1}) ≅ eFirst ≫ iU ≫ A.whiskerLeft E) ∧
        square.apex = N.X.toSchPseudofunctor ∧ HEq square.fst g.left ∧
          HEq square.snd d.left ∧ HEq square.comm e :=
    fun g p π hp hπ θ hc inc iG iU E eπ hiF hiG hiU hE hn => by
  have ext := forgettingCone_extension hiF hiG (TauCeti.Stack.twoFiberProduct.fst p π)
    g.left q hc eFirst π₀ θ (fun T => (twoFibreProductStack p π).isGroupoid T.unop)
    he iU hiU E hE eπ hn
  refine Exists.elim ext fun k hk => ?_
  refine Nonempty.elim hk.2.1 fun l => ?_
  have sq := forgettingCone_squareOver (N := StackOver.ofSlice F hF hFS)
    (M := StackOver.ofSlice G hG hGS) (B := B) (C := C) g p π hp hπ k hk.1 l
  refine Exists.elim sq fun d hd => ?_
  refine Exists.elim hd fun r hr => ?_
  refine Exists.elim hr fun e he' => ?_
  exact Exists.elim he'.2 fun square hs => ⟨d, e, square, k, l, r, he'.1, hk.2.2, hs⟩

end HodgeAtoms.Stack
