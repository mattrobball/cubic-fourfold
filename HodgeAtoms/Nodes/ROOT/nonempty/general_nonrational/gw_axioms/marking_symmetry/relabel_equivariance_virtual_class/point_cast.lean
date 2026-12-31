module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.stable_map_relabeling_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_target_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_slice_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_compared_leg
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_compared_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_forgetful_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pot_on_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pot_of_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.universal_curve_relabel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.prestable_curve_relabel
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.prestable_curve_stack_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.slice_restriction_over
public import Mathlib.CategoryTheory.Bicategory.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_coherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.slice_point_transport.api

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Point transport with the domain of the first leg identified with an absolute realization. -/
theorem relabelSlicePointTransport_cast
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := degreeStableMapProperty Y n β
    let M₀ := P.fullsubcategory
    let B₀ := prestableCurveStack n S
    let C := universalPrestableCurve.{0} n
    let C₀ := C.over S
    let q₀ := C.projectionOver S
    let pLarge := degreeForgetfulMorphism Y n β
    let qLarge := liftStrongTrans.{1} q₀ ≫ markedCurveStackLiftToFamilies n S
    let U₀ := tautologicalCurve Y n β
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    let Cabs : SchPseudofunctor.{0} := sliceExtension C₀
    ∀ (p₀ : M₀ ⟶ B₀)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge),
    ∀ (iM : M₀ ⟶ abs.comp Mabs)
      (iB : B₀ ⟶ abs.comp Babs)
      (iC : C₀ ⟶ abs.comp Cabs)
      (p : Mabs ⟶ Babs)
      (q : Cabs ⟶ Babs)
      (ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
      (iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
    IsSliceInclusion.{1, 0, 0, 1} M₀ iM →
    IsSliceInclusion.{1, 0, 0, 1} B₀ iB →
    IsSliceInclusion.{1, 0, 0, 1} C₀ iC →
    let U := TauCeti.Stack.twoFiberProduct p q
    let π := TauCeti.Stack.twoFiberProduct.fst p q
    let p' := TauCeti.Stack.twoFiberProduct.snd p q
    let comm := twoFibreProductComm p q
    let π₀ : U₀.1 ⟶ M₀.comp catULift.{1} := U₀.2
    let p₀' : U₀.1 ⟶ C₀.comp catULift.{1} := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
    let U₀abs := sliceExtension U₀.1
    ∀ (iU : U₀.1 ⟶ abs.comp U₀abs)
      (eAbs : U₀abs ⟶ U.comp catULift.{1}),
      let leftπ := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)
      let rightπ := π₀ ≫ liftStrongTrans.{1} iM
      let leftp' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} p')
      let rightp' := p₀' ≫ liftStrongTrans.{1} iC
      ∀ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
        (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
    let cell :=
      ∀ (T : Over S) (x : U₀.1.obj ⟨op T⟩),
        let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let y : U.obj b := (eAbs.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
        ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (q₀.app t).toFunctor.obj x.snd,
          ((markedCurveStackLiftToFamilies n S).app t).toFunctor.map (ULiftHom.up.map m.hom) =
            (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
          (comm.hom.as.app b).toNatTrans.app y ≫
              (q.app b).toFunctor.map ((ep' t).hom.toNatTrans.app x).down ≫
              (iq.hom.as.app t).toNatTrans.app x.snd =
            (p.app b).toFunctor.map ((eπ t).hom.toNatTrans.app x).down ≫
              (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom
    cell →
    let b := abs.whiskerLeft (markedCurveStackReindex.{0} n σ)
    let c := abs.whiskerLeft (curvePseudofunctorReindex.{0} n σ)
    let r := markedMapReindexSlice Y.structureMap n P σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη)
    ∀ (N : SchPseudofunctor.{0}) (hN : Mabs = N) (B' C' : SchPseudofunctor.{0})
      (hB' : B' = Babs) (hC' : C' = Cabs) (Rm : N ⟶ N) (Bm : B' ⟶ B') (Cm : C' ⟶ C'),
      IsCoherentSliceComparison hN.symm hN.symm r Rm →
      IsCoherentSliceComparison hB' hB' b Bm →
      IsCoherentSliceComparison hC' hC' c Cm →
      ∀ (pM : N ⟶ B') (qC : C' ⟶ B'), HEq pM p → HEq qC q →
      ∀ hV : U = TauCeti.Stack.twoFiberProduct pM qC,
      ∀ eM : U₀abs ⟶ (TauCeti.Stack.twoFiberProduct pM qC).comp catULift.{1},
      eM =
        cast (congrArg (fun V : SchPseudofunctor.{0} => U₀abs ⟶ V.comp catULift.{1}) hV) eAbs →
      let πM := TauCeti.Stack.twoFiberProduct.fst pM qC
      let ρM := TauCeti.Stack.twoFiberProduct.snd pM qC
      let wM := twoFibreProductComm pM qC
      (∀ W : Scheme.{0}, (eAbs.app ⟨op W⟩).toFunctor.IsEquivalence) →
      (∀ W : Scheme.{0}, (eM.app ⟨op W⟩).toFunctor.IsEquivalence) ∧
      ∃ (E : Rm ≫ pM ≅ pM ≫ Bm) (D : Cm ≫ qC ≅ qC ≫ Bm),
        let L := (α_ πM Rm pM) ≪≫ whiskerLeftIso πM E ≪≫ (α_ πM pM Bm).symm ≪≫ whiskerRightIso wM Bm
        let H := (α_ ρM Cm qC) ≪≫ whiskerLeftIso ρM D ≪≫ (α_ ρM qC Bm).symm
        let f := TauCeti.Stack.twoFiberProduct.lift pM qC (πM ≫ Rm) (ρM ≫ Cm) (L ≪≫ H.symm)
        ∀ (W : Scheme.{0}) (k : W ⟶ S),
          let a := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
          let A : U₀.1.obj a → (TauCeti.Stack.twoFiberProduct pM qC).obj ⟨op W⟩ :=
            fun x => (eM.app ⟨op W⟩).toFunctor.obj ((iU.app a).toFunctor.obj x)
          let V := ((universalTargetMorphism Y n β).app a).toFunctor
          ∀ x, ∃ y, Nonempty ((f.app ⟨op W⟩).toFunctor.obj (A x) ≅ A y) ∧
            universalTargetCodomainPoint Y (V.obj y) = universalTargetCodomainPoint Y (V.obj x) := by
  intro S P M₀ B₀ C C₀ q₀ pLarge qLarge U₀ abs Mabs Babs Cabs p₀ mp
    iM iB iC p q ip iq hM hB hC U π p' comm π₀ p₀' U₀abs iU eAbs leftπ rightπ leftp'
    rightp' eπ ep' cell hc b c r N hN B' C' hB' hC'
  cases hN
  subst B' C'
  intro Rm Bm Cm hr hb hcm pM qC hp hq
  obtain rfl := (eq_of_heq hp).symm
  obtain rfl := (eq_of_heq hq).symm
  intro hV eM hEm
  subst eM
  intro πM ρM wM hF
  exact ⟨hF, relabelSlicePointTransport Y n β σ p₀ mp iM iB iC p q ip iq hM hB hC
    iU eAbs eπ ep' hc Rm Bm Cm hr hb hcm⟩

end HodgeAtoms.Stack
