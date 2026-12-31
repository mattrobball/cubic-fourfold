module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.hasStableMapForgettingGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.stable_map_forgetting_selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgettingCone_restrict

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] IsCoherentSliceComparison sliceExtension actualStabilizationStableRange

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The selected Cartesian cone, with its right leg identified over the full slice. -/
theorem forgetting_selected_finish
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    {B : StackOver (Spec (.of ℂ))}
    {D : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ, IsGroupoid (D.obj ⟨T⟩))
    (hS : D.IsStack (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (h : StackInGroupoids.Hom (StackOver.ofSlice D hG hS).X (schemeStack (Spec (.of ℂ)))) :
    let C : StackOver (Spec (.of ℂ)) := ⟨(StackOver.ofSlice D hG hS).X, h⟩
    ∀
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B.X)
    (π : StackInGroupoids.Hom C.X B.X)
    (_hp : Nonempty ((p ≫ B.toBase : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
        (schemeStack (Spec (.of ℂ))).toSchPseudofunctor) ≅ (stableMapDMRealization Y n β).toBase))
    (_hπ : Nonempty ((π ≫ B.toBase : C.X.toSchPseudofunctor ⟶
        (schemeStack (Spec (.of ℂ))).toSchPseudofunctor) ≅ C.toBase)),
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
    let s := (actualStabilizationStableRange Y n β hStable).2.val
    let g : StackOver.Hom N (stableMapDMRealization Y n β) := s.2.1
    let eFirst := s.2.2.1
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
      ∀ (iD : D ⟶ A.comp (sliceExtension D))
        (t : U ⟶ D.comp catULift.{1})
        (ep : ∀ T, (iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} snd)).app T ≅
          (t ≫ liftStrongTrans.{1} iD).app T),
        IsSliceInclusion.{1, 0, 0, 1} D iD →
        (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          U.map f ◁ (ep b).hom ≫ ((t ≫ liftStrongTrans.{1} iD).naturality f).hom =
            ((iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} snd)).naturality f).hom ≫
              (ep a).hom ▷ ((A.comp (sliceExtension D)).comp catULift.{1}).map f) →
      ∃ (d : StackOver.Hom N C)
        (e : (g.left ≫ p : N.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ d.left ≫ π)
        (square : TwoCartesianSquare p π),
        (∃ (i : F ⟶ A.comp (sliceExtension F)) (k : N.X.toSchPseudofunctor ⟶ V)
        (l : k ≫ fst ≅ g.left) (r : k ≫ snd ≅ d.left),
        IsSliceInclusion.{1, 0, 0, 1} F i ∧
        l.hom ▷ p ≫ e.hom = (α_ k fst p).hom ≫ k ◁ (twoFibreProductComm p π).hom ≫
          (α_ k snd π).inv ≫ r.hom ▷ π ∧
        Nonempty (liftStrongTrans.{1} (i ≫ A.whiskerLeft
          (eqToHom (degreeForgetfulMorphism_realization Y (n+1) β).symm ≫ k)) ≫
          eqToHom (pseudofunctor_comp_assoc A V catULift.{1}) ≅ eFirst ≫ iU ≫ A.whiskerLeft E)) ∧
        Nonempty (sliceExtensionMap (unliftStrongTrans.{1} (eFirst ≫ t)) ≅ d.left) ∧
        square.apex = N.X.toSchPseudofunctor ∧ HEq square.fst g.left ∧
          HEq square.snd d.left ∧ HEq square.comm e :=
  fun p π hp hπ inc iG iU E eπ hiF hiG hiU hE hn iD t ep hiD hnp => by
  let C : StackOver (Spec (.of ℂ)) := ⟨(StackOver.ofSlice D hG hS).X, h⟩
  refine (stableMapForgettingGeometry_selected Y n β hStable (B := B) (C := C)
    p π hp hπ inc iG iU E eπ hiF hiG hiU hE hn).elim fun d hd => ?_
  refine hd.elim fun e hd => hd.elim fun square hd => hd.elim fun k hd =>
    hd.elim fun l hd => hd.elim fun r hd => ?_
  refine ⟨d, e, square, ⟨inc, k, l, r, hiF, hd.1, hd.2.1⟩, ?_, hd.2.2⟩
  have hr := forgettingCone_restrict (V := TauCeti.Stack.twoFiberProduct p π)
    hiF hiD (TauCeti.Stack.twoFiberProduct.snd p π)
    (actualStabilizationStableRange Y n β hStable).2.val.2.2.1 t iU E ep hnp k hd.2.1
  exact hr.elim fun z => ⟨z.symm ≪≫ r⟩

end HodgeAtoms.Stack
