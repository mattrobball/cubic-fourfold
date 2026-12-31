module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.affine_section_basis_gives_immersion.section_trivialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws.api.chartTransition_coreFiber_coordChange

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

@[expose] public section

open AlgebraicGeometry Bundle CategoryTheory MonoidalCategory TopologicalSpace
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- Evaluation of pure tensors of the preferred algebraic generators gives nonzero
coordinates, with overlap multipliers equal to the products of the factor transitions. -/
@[blueprint "analytic_tensor_product_frames_coordinate_product"]
theorem analyticTensorProductFrames_coordinateProduct
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K))
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    let X := Point K Y
    let A := generalAnalyticLineBundle Y L
    let B := generalAnalyticLineBundle Y M
    let N := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M
    let C := generalAnalyticLineBundle Y N
    let tL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let tM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
    let tN := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
    let U (b : X) := tL.X (A.indexAt b) ⊓ tM.X (B.indexAt b)
    let v (b : X) : Γ(N.obj, U b) :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).inv.app (U b)
        (Scheme.Modules.tmulRight L.obj
          (M.obj.presheaf.map (infLERight _ _).op
            (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b))))
          (L.obj.presheaf.map (infLELeft _ _).op
            (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b)))))
    let c (b x : X) : K :=
      let j := C.indexAt x
      Point.evaluate (U b ⊓ tN.X j)
        (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j)
          (infLERight _ _) (N.obj.presheaf.map (infLELeft _ _).op (v b))) x
    (∀ b x, x ∈ Point.overOpen (U b) → c b x ≠ 0) ∧
      (∀ a b x, x ∈ Point.overOpen (U a) → x ∈ Point.overOpen (U b) →
        c a x = (chartTransition K X A.Fiber a b x * chartTransition K X B.Fiber a b x) * c b x) := by
  dsimp only
  let X := Point K Y
  let A := generalAnalyticLineBundle Y L
  let B := generalAnalyticLineBundle Y M
  let N := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M
  let C := generalAnalyticLineBundle Y N
  let tL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let tM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
  let tN := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
  let U (b : X) := tL.X (A.indexAt b) ⊓ tM.X (B.indexAt b)
  let v (b : X) : Γ(N.obj, U b) :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).inv.app (U b)
      (Scheme.Modules.tmulRight L.obj
        (M.obj.presheaf.map (infLERight _ _).op
          (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b))))
        (L.obj.presheaf.map (infLELeft _ _).op
          (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b)))))
  let c (b x : X) : K :=
    let j := C.indexAt x
    Point.evaluate (U b ⊓ tN.X j)
      (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j)
        (infLERight _ _) (N.obj.presheaf.map (infLELeft _ _).op (v b))) x
  have htransL {a b : X} {x : X}
      (ha : x ∈ (trivializationAt K A.Fiber a).baseSet)
      (hb : x ∈ (trivializationAt K A.Fiber b).baseSet) :
      chartTransition K X A.Fiber a b x =
        Point.evaluate (tL.X (A.indexAt a) ⊓ tL.X (A.indexAt b))
          (Scheme.Modules.trivializationCoordinate L.obj (tL.iso (A.indexAt b))
            (infLERight _ _) (L.obj.presheaf.map (infLELeft _ _).op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a))))) x := by
    rw [HodgeAtoms.chartTransition_coreFiber_coordChange (Z := A) ha hb]
    have h := congrArg (fun f : K →L[K] K => f 1)
      (HodgeAtoms.generalAnalyticLineBundle_coordChange_eq Y L
        (A.indexAt a) (A.indexAt b) x)
    simpa using h
  have htransM {a b : X} {x : X}
      (ha : x ∈ (trivializationAt K B.Fiber a).baseSet)
      (hb : x ∈ (trivializationAt K B.Fiber b).baseSet) :
      chartTransition K X B.Fiber a b x =
        Point.evaluate (tM.X (B.indexAt a) ⊓ tM.X (B.indexAt b))
          (Scheme.Modules.trivializationCoordinate M.obj (tM.iso (B.indexAt b))
            (infLERight _ _) (M.obj.presheaf.map (infLELeft _ _).op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))))) x := by
    rw [HodgeAtoms.chartTransition_coreFiber_coordChange (Z := B) ha hb]
    have h := congrArg (fun f : K →L[K] K => f 1)
      (HodgeAtoms.generalAnalyticLineBundle_coordChange_eq Y M
        (B.indexAt a) (B.indexAt b) x)
    simpa using h
  constructor
  · intro b x hx
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left L.obj := L.property
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left M.obj := M.property
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left N.obj := N.property
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left (L.obj ⊗ M.obj) :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left).prop_of_iso
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M) N.property
    change x.underlying ∈ U b at hx
    have hxa : x.underlying ∈ tL.X (A.indexAt b) := hx.1
    have hxb : x.underlying ∈ tM.X (B.indexAt b) := hx.2
    let iL : U b ⟶ tL.X (A.indexAt b) := infLELeft _ _
    let iM : U b ⟶ tM.X (B.indexAt b) := infLERight _ _
    have hgenL : x.underlying ∈ L.obj.nonvanishingLocus
        (L.obj.presheaf.map iL.op
          (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b)))) := by
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact ⟨hx, hxa⟩
    have hgenM : x.underlying ∈ M.obj.nonvanishingLocus
        (M.obj.presheaf.map iM.op
          (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b)))) := by
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact ⟨hx, hxb⟩
    let q := Scheme.Modules.tmulRight L.obj
      (M.obj.presheaf.map iM.op
        (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b))))
      (L.obj.presheaf.map iL.op
        (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b))))
    have hnv : x.underlying ∈ N.obj.nonvanishingLocus (v b) := by
      change x.underlying ∈ N.obj.nonvanishingLocus
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).symm.hom.app
          (U b) q)
      rw [Scheme.Modules.nonvanishingLocus_hom_app
        (φ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).symm),
        HodgeAtoms.nonvanishingLocus_tmulRight]
      exact ⟨hgenL, hgenM⟩
    let j := C.indexAt x
    let V : Y.left.Opens := U b ⊓ tN.X j
    let iV : V ⟶ U b := infLELeft _ _
    let iT : V ⟶ tN.X j := infLERight _ _
    have hxV : x.underlying ∈ V := by
      have hC : x ∈ C.baseSet j := C.mem_baseSet_at x
      simp only [C, generalAnalyticLineBundle_eq] at hC
      exact ⟨hx, hC⟩
    have hnvV : x.underlying ∈ N.obj.nonvanishingLocus
        (N.obj.presheaf.map iV.op (v b)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact ⟨hxV, hnv⟩
    have hbasic : x.underlying ∈ Y.left.basicOpen
        (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iT
          (N.obj.presheaf.map iV.op (v b))) := by
      simpa only [Scheme.Modules.nonvanishingLocus_eq_basicOpen (tN.iso j) iT] using hnvV
    have hxV' : x ∈ Point.overOpen V := by
      change x.underlying ∈ V
      exact hxV
    have hbasic' : x ∈ Point.overOpen
        (Y.left.basicOpen (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iT
          (N.obj.presheaf.map iV.op (v b)))) := by
      change x.underlying ∈ Y.left.basicOpen _
      exact hbasic
    have h : c b x ≠ 0 := by
      change Point.evaluate V
        (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iT
          (N.obj.presheaf.map iV.op (v b))) x ≠ 0
      exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero _ x hxV').mp hbasic'
    exact h
  · intro a b x hxa hxb
    have h : c a x =
        (chartTransition K X A.Fiber a b x * chartTransition K X B.Fiber a b x) * c b x := by
      change x.underlying ∈ U a at hxa
      change x.underlying ∈ U b at hxb
      let j := C.indexAt x
      let W : Y.left.Opens := (U a ⊓ U b) ⊓ tN.X j
      have hxt : x.underlying ∈ tN.X j := by
        have hC : x ∈ C.baseSet (C.indexAt x) := C.mem_baseSet_at x
        simp only [j, C, generalAnalyticLineBundle_eq] at hC ⊢
        exact hC
      have hW : x.underlying ∈ W := ⟨⟨hxa, hxb⟩, hxt⟩
      have hWa : W ≤ U a := inf_le_left.trans inf_le_left
      have hWb : W ≤ U b := inf_le_left.trans inf_le_right
      have hWaL : W ≤ tL.X (A.indexAt a) := hWa.trans inf_le_left
      have hWaM : W ≤ tM.X (B.indexAt a) := hWa.trans inf_le_right
      have hWbL : W ≤ tL.X (A.indexAt b) := hWb.trans inf_le_left
      have hWbM : W ≤ tM.X (B.indexAt b) := hWb.trans inf_le_right
      let iWa : W ⟶ U a := homOfLE hWa
      let iWb : W ⟶ U b := homOfLE hWb
      let iWaL : W ⟶ tL.X (A.indexAt a) := homOfLE hWaL
      let iWaM : W ⟶ tM.X (B.indexAt a) := homOfLE hWaM
      let iWbL : W ⟶ tL.X (A.indexAt b) := homOfLE hWbL
      let iWbM : W ⟶ tM.X (B.indexAt b) := homOfLE hWbM
      let rL : Γ(Y.left, W) :=
        Scheme.Modules.trivializationCoordinate L.obj (tL.iso (A.indexAt b)) iWbL
          (L.obj.presheaf.map iWaL.op
            (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a))))
      let rM : Γ(Y.left, W) :=
        Scheme.Modules.trivializationCoordinate M.obj (tM.iso (B.indexAt b)) iWbM
          (M.obj.presheaf.map iWaM.op
            (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))))
      have hgenL :
          L.obj.presheaf.map iWaL.op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a))) =
            rL • L.obj.presheaf.map iWbL.op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b))) := by
        simpa [rL] using
          (Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
            L.obj (tL.iso (A.indexAt b)) iWbL
            (L.obj.presheaf.map iWaL.op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a)))))
      have hgenM :
          M.obj.presheaf.map iWaM.op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))) =
            rM • M.obj.presheaf.map iWbM.op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b))) := by
        simpa [rM] using
          (Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
            M.obj (tM.iso (B.indexAt b)) iWbM
            (M.obj.presheaf.map iWaM.op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a)))))
      have hrestrA : N.obj.presheaf.map iWa.op (v a) =
          (Scheme.Modules.Hom.app
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).inv W)
            (Scheme.Modules.tmulRight L.obj
              (M.obj.presheaf.map iWaM.op
                (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))))
              (L.obj.presheaf.map iWaL.op
                (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a))))) := by
        dsimp [v]
        have hnat := ((Scheme.Modules.Hom.mapPresheaf
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).inv).naturality_apply
            iWa.op (Scheme.Modules.tmulRight L.obj
            (M.obj.presheaf.map (infLERight _ _).op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))))
            (L.obj.presheaf.map (infLELeft _ _).op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a))))))
        rw [Scheme.Modules.map_tmulRight] at hnat
        have hcompL : iWa ≫ infLELeft _ _ = iWaL := Subsingleton.elim _ _
        have hcompM : iWa ≫ infLERight _ _ = iWaM := Subsingleton.elim _ _
        have hfactorL : L.obj.presheaf.map iWa.op
            (L.obj.presheaf.map (infLELeft _ _).op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a)))) =
            L.obj.presheaf.map iWaL.op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a))) := by
          rw [← Functor.map_comp_apply, ← op_comp, hcompL]
        have hfactorM : M.obj.presheaf.map iWa.op
            (M.obj.presheaf.map (infLERight _ _).op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a)))) =
            M.obj.presheaf.map iWaM.op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))) := by
          rw [← Functor.map_comp_apply, ← op_comp, hcompM]
        rw [hfactorM, hfactorL] at hnat
        exact hnat.symm
      have hrestrB : N.obj.presheaf.map iWb.op (v b) =
          (Scheme.Modules.Hom.app
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).inv W)
            (Scheme.Modules.tmulRight L.obj
              (M.obj.presheaf.map iWbM.op
                (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b))))
              (L.obj.presheaf.map iWbL.op
                (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b))))) := by
        dsimp [v]
        have hnat := ((Scheme.Modules.Hom.mapPresheaf
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).inv).naturality_apply
            iWb.op (Scheme.Modules.tmulRight L.obj
            (M.obj.presheaf.map (infLERight _ _).op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b))))
            (L.obj.presheaf.map (infLELeft _ _).op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b))))))
        rw [Scheme.Modules.map_tmulRight] at hnat
        have hcompL : iWb ≫ infLELeft _ _ = iWbL := Subsingleton.elim _ _
        have hcompM : iWb ≫ infLERight _ _ = iWbM := Subsingleton.elim _ _
        have hfactorL : L.obj.presheaf.map iWb.op
            (L.obj.presheaf.map (infLELeft _ _).op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b)))) =
            L.obj.presheaf.map iWbL.op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b))) := by
          rw [← Functor.map_comp_apply, ← op_comp, hcompL]
        have hfactorM : M.obj.presheaf.map iWb.op
            (M.obj.presheaf.map (infLERight _ _).op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b)))) =
            M.obj.presheaf.map iWbM.op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b))) := by
          rw [← Functor.map_comp_apply, ← op_comp, hcompM]
        rw [hfactorM, hfactorL] at hnat
        exact hnat.symm
      have hpure : Scheme.Modules.tmulRight L.obj
          (M.obj.presheaf.map iWaM.op
            (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))))
          (L.obj.presheaf.map iWaL.op
            (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a)))) =
          (rL * rM) • Scheme.Modules.tmulRight L.obj
            (M.obj.presheaf.map iWbM.op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b))))
            (L.obj.presheaf.map iWbL.op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b)))) := by
        rw [hgenM, hgenL, Scheme.Modules.tmulRight_smul, map_smul, smul_smul]
        rw [mul_comm rM rL]
      have hsection : N.obj.presheaf.map iWa.op (v a) =
          (rL * rM) • N.obj.presheaf.map iWb.op (v b) := by
        calc
          _ = Scheme.Modules.Hom.app
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).inv W
              (Scheme.Modules.tmulRight L.obj
                (M.obj.presheaf.map iWaM.op
                  (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))))
                (L.obj.presheaf.map iWaL.op
                  (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a))))) := hrestrA
          _ = Scheme.Modules.Hom.app
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).inv W
              ((rL * rM) • Scheme.Modules.tmulRight L.obj
                (M.obj.presheaf.map iWbM.op
                  (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b))))
                (L.obj.presheaf.map iWbL.op
                  (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b))))) := by
                exact congrArg _ hpure
          _ = (rL * rM) • Scheme.Modules.Hom.app
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L M).inv W
              (Scheme.Modules.tmulRight L.obj
                (M.obj.presheaf.map iWbM.op
                  (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt b))))
                (L.obj.presheaf.map iWbL.op
                  (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt b))))) := by
                exact Scheme.Modules.Hom.app_smul _ _ _
          _ = (rL * rM) • N.obj.presheaf.map iWb.op (v b) :=
                congrArg (fun s => (rL * rM) • s) hrestrB.symm
      let Va : Y.left.Opens := U a ⊓ tN.X j
      let Vb : Y.left.Opens := U b ⊓ tN.X j
      have hWVa : W ≤ Va := le_inf hWa inf_le_right
      have hWVb : W ≤ Vb := le_inf hWb inf_le_right
      let iVa : Va ⟶ U a := infLELeft _ _
      let iVb : Vb ⟶ U b := infLELeft _ _
      let iVaT : Va ⟶ tN.X j := infLERight _ _
      let iVbT : Vb ⟶ tN.X j := infLERight _ _
      let iWVa : W ⟶ Va := homOfLE hWVa
      let iWVb : W ⟶ Vb := homOfLE hWVb
      let iWT : W ⟶ tN.X j := homOfLE (show W ≤ tN.X j from inf_le_right)
      have hcompA : iWVa ≫ iVa = iWa := Subsingleton.elim _ _
      have hcompB : iWVb ≫ iVb = iWb := Subsingleton.elim _ _
      have hcompAT : iWVa ≫ iVaT = iWT := Subsingleton.elim _ _
      have hcompBT : iWVb ≫ iVbT = iWT := Subsingleton.elim _ _
      have hmapA : N.obj.presheaf.map iWa.op (v a) =
          N.obj.presheaf.map iWVa.op (N.obj.presheaf.map iVa.op (v a)) := by
        rw [← Functor.map_comp_apply, ← op_comp, hcompA]
      have hmapB : N.obj.presheaf.map iWb.op (v b) =
          N.obj.presheaf.map iWVb.op (N.obj.presheaf.map iVb.op (v b)) := by
        rw [← Functor.map_comp_apply, ← op_comp, hcompB]
      have hcoordSection :
          Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
              (N.obj.presheaf.map iWa.op (v a)) =
            (rL * rM) • Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
              (N.obj.presheaf.map iWb.op (v b)) := by
        rw [hsection, LinearEquiv.map_smul]
      have hcoordA :
          Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
              (N.obj.presheaf.map iWa.op (v a)) =
            Y.left.presheaf.map iWVa.op
              (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iVaT
                (N.obj.presheaf.map iVa.op (v a))) := by
        rw [hmapA]
        simpa only [hcompAT] using
          (Scheme.Modules.trivializationCoordinate_map N.obj (tN.iso j) iVaT iWVa
            (N.obj.presheaf.map iVa.op (v a)))
      have hcoordB :
          Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
              (N.obj.presheaf.map iWb.op (v b)) =
            Y.left.presheaf.map iWVb.op
              (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iVbT
                (N.obj.presheaf.map iVb.op (v b))) := by
        rw [hmapB]
        simpa only [hcompBT] using
          (Scheme.Modules.trivializationCoordinate_map N.obj (tN.iso j) iVbT iWVb
            (N.obj.presheaf.map iVb.op (v b)))
      have hxW : x ∈ Point.overOpen W := by
        change x.underlying ∈ W
        exact hW
      have hcoordEvalA : Point.evaluate W
          (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
            (N.obj.presheaf.map iWa.op (v a))) x = c a x := by
        rw [hcoordA, ← Point.evaluate_res hWVa _ x hxW]
      have hcoordEvalB : Point.evaluate W
          (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
            (N.obj.presheaf.map iWb.op (v b))) x = c b x := by
        rw [hcoordB, ← Point.evaluate_res hWVb _ x hxW]
      have hevalMul (s t : Γ(Y.left, W)) :
          Point.evaluate W (s * t) x = Point.evaluate W s x * Point.evaluate W t x := by
        simp only [← Point.evaluationHom_apply W ⟨x, hxW⟩, map_mul]
      have hevalCoord :
          Point.evaluate W
              (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
                (N.obj.presheaf.map iWa.op (v a))) x =
            (Point.evaluate W rL x * Point.evaluate W rM x) *
              Point.evaluate W
                (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
                  (N.obj.presheaf.map iWb.op (v b))) x := by
        calc
          _ = Point.evaluate W ((rL * rM) *
              Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
                (N.obj.presheaf.map iWb.op (v b))) x := by
                rw [hcoordSection, smul_eq_mul]
          _ = Point.evaluate W (rL * rM) x *
              Point.evaluate W
                (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
                  (N.obj.presheaf.map iWb.op (v b))) x := hevalMul _ _
          _ = (Point.evaluate W rL x * Point.evaluate W rM x) *
              Point.evaluate W
                (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
                  (N.obj.presheaf.map iWb.op (v b))) x := by
                rw [hevalMul]
      let OL : Y.left.Opens := tL.X (A.indexAt a) ⊓ tL.X (A.indexAt b)
      let OM : Y.left.Opens := tM.X (B.indexAt a) ⊓ tM.X (B.indexAt b)
      let iWOL : W ⟶ OL := homOfLE (le_inf hWaL hWbL)
      let iWOM : W ⟶ OM := homOfLE (le_inf hWaM hWbM)
      let rL0 : Γ(Y.left, OL) :=
        Scheme.Modules.trivializationCoordinate L.obj (tL.iso (A.indexAt b))
          (infLERight _ _) (L.obj.presheaf.map (infLELeft _ _).op
            (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a))))
      let rM0 : Γ(Y.left, OM) :=
        Scheme.Modules.trivializationCoordinate M.obj (tM.iso (B.indexAt b))
          (infLERight _ _) (M.obj.presheaf.map (infLELeft _ _).op
            (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))))
      have hsourceL : L.obj.presheaf.map iWaL.op
          (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a))) =
          L.obj.presheaf.map iWOL.op
            (L.obj.presheaf.map (infLELeft _ _).op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a)))) := by
        rw [← Functor.map_comp_apply, ← op_comp]
        congr 1
      have hsourceM : M.obj.presheaf.map iWaM.op
          (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))) =
          M.obj.presheaf.map iWOM.op
            (M.obj.presheaf.map (infLELeft _ _).op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a)))) := by
        rw [← Functor.map_comp_apply, ← op_comp]
        congr 1
      have hcoordRestrL := Scheme.Modules.trivializationCoordinate_map L.obj
        (tL.iso (A.indexAt b)) (infLERight _ _) iWOL
        (L.obj.presheaf.map (infLELeft _ _).op
          (Scheme.Modules.trivializationGenerator L.obj (tL.iso (A.indexAt a))))
      have hcoordRestrM := Scheme.Modules.trivializationCoordinate_map M.obj
        (tM.iso (B.indexAt b)) (infLERight _ _) iWOM
        (M.obj.presheaf.map (infLELeft _ _).op
          (Scheme.Modules.trivializationGenerator M.obj (tM.iso (B.indexAt a))))
      have hcompOL : iWOL ≫ infLERight _ _ = iWbL := Subsingleton.elim _ _
      have hcompOM : iWOM ≫ infLERight _ _ = iWbM := Subsingleton.elim _ _
      rw [hcompOL] at hcoordRestrL
      rw [hcompOM] at hcoordRestrM
      have hrL : rL = Y.left.presheaf.map iWOL.op rL0 := by
        dsimp [rL, rL0]
        rw [hsourceL]
        exact hcoordRestrL
      have hrM : rM = Y.left.presheaf.map iWOM.op rM0 := by
        dsimp [rM, rM0]
        rw [hsourceM]
        exact hcoordRestrM
      have hmemLa : x ∈ (trivializationAt K A.Fiber a).baseSet := by
        change x ∈ A.baseSet (A.indexAt a)
        have h := hxa.1; simp only [A, generalAnalyticLineBundle_eq] at h ⊢; exact h
      have hmemLb : x ∈ (trivializationAt K A.Fiber b).baseSet := by
        change x ∈ A.baseSet (A.indexAt b)
        have h := hxb.1; simp only [A, generalAnalyticLineBundle_eq] at h ⊢; exact h
      have hmemMa : x ∈ (trivializationAt K B.Fiber a).baseSet := by
        change x ∈ B.baseSet (B.indexAt a)
        have h := hxa.2; simp only [B, generalAnalyticLineBundle_eq] at h ⊢; exact h
      have hmemMb : x ∈ (trivializationAt K B.Fiber b).baseSet := by
        change x ∈ B.baseSet (B.indexAt b)
        have h := hxb.2; simp only [B, generalAnalyticLineBundle_eq] at h ⊢; exact h
      have hevalRL : Point.evaluate W rL x = chartTransition K X A.Fiber a b x := by
        rw [hrL, ← Point.evaluate_res (le_inf hWaL hWbL) rL0 x hxW]
        exact (htransL hmemLa hmemLb).symm
      have hevalRM : Point.evaluate W rM x = chartTransition K X B.Fiber a b x := by
        rw [hrM, ← Point.evaluate_res (le_inf hWaM hWbM) rM0 x hxW]
        exact (htransM hmemMa hmemMb).symm
      calc
        c a x = Point.evaluate W
            (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
              (N.obj.presheaf.map iWa.op (v a))) x := hcoordEvalA.symm
        _ = (Point.evaluate W rL x * Point.evaluate W rM x) *
            Point.evaluate W
              (Scheme.Modules.trivializationCoordinate N.obj (tN.iso j) iWT
                (N.obj.presheaf.map iWb.op (v b))) x := hevalCoord
        _ = (chartTransition K X A.Fiber a b x * chartTransition K X B.Fiber a b x) *
            c b x := by rw [hevalRL, hevalRM, hcoordEvalB]
    exact h

end HodgeAtoms
