module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgetting_realizations

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] IsCoherentSliceComparison sliceExtension

set_option backward.isDefEq.respectTransparency false in
theorem stableMapForgettingGeometry_square
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackOver (Spec (.of ℂ))}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B.X)
    (π : StackInGroupoids.Hom C.X B.X)
    (hp : Nonempty ((p ≫ B.toBase : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
        (schemeStack (Spec (.of ℂ))).toSchPseudofunctor) ≅ (stableMapDMRealization Y n β).toBase))
    (hπ : Nonempty ((π ≫ B.toBase : C.X.toSchPseudofunctor ⟶
        (schemeStack (Spec (.of ℂ))).toSchPseudofunctor) ≅ C.toBase)) :
    let S := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let F := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let G := (degreeStableMapProperty Y n β).fullsubcategory
    let U := (tautologicalCurve Y n β).1
    let V := TauCeti.Stack.twoFiberProduct p π
    let fst := TauCeti.Stack.twoFiberProduct.fst p π
    let snd := TauCeti.Stack.twoFiberProduct.snd p π
    let A := (Over.forget S).op.toPseudofunctor
    let N := stableMapDMRealization Y (n+1) β
    ∀ (q : F ⟶ G) (g : StackOver.Hom N (stableMapDMRealization Y n β))
      (eFirst : F.comp catULift.{1} ⟶ U),
      (eFirst ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} q) →
      IsCoherentSliceComparison (S₁ := sliceExtension F) (S₂ := sliceExtension G) rfl rfl q g.left →
      (∀ T : LocallyDiscrete (Over S)ᵒᵖ, (eFirst.app T).toFunctor.IsEquivalence) →
    ∀ (inc : F ⟶ A.comp (sliceExtension F)) (iG : G ⟶ A.comp (sliceExtension G))
      (iU : U ⟶ A.comp (sliceExtension U)) (E : sliceExtension U ⟶ V.comp catULift.{1})
      (eπ : ∀ T, (iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} fst)).app T ≅
        ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iG).app T),
      IsSliceInclusion.{1, 0, 0, 1} F inc →
      IsSliceInclusion.{1, 0, 0, 1} G iG →
      IsSliceInclusion.{1, 0, 1, 1} U iU →
      (∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence) →
      (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
        U.map f ◁ (eπ b).hom ≫ (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iG).naturality f).hom =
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
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n+1) β
  fun q g eFirst θ hc he inc iG iU E eπ hiF hiG hiU hE hn => by
  have res := @forgettingCone_of_realizations (Spec (.of ℂ)) B C
    (degreeStableMapProperty Y (n+1) β).fullsubcategory
    (degreeStableMapProperty Y n β).fullsubcategory (tautologicalCurve Y n β).1
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n+1) β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (n+1) β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    q eFirst (tautologicalCurve Y n β).2 he g p π hp hπ θ hc inc iG iU E eπ hiF hiG hiU hE hn
  exact res

end HodgeAtoms.Stack
