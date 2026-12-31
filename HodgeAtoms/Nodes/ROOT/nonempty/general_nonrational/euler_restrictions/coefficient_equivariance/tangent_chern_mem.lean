module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.actual_tangent_first_chern_class_tc
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.line_bundle_type_11
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.AlgebraicTopology.Singular.Additivity

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum ContDiff Manifold

namespace HodgeAtoms

/-- The first Chern class of the tangent bundle lies in the space `A_Y` of complexified rational
Hodge classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.tangent_chern_mem"]
theorem actualTangentFirstChernClassTC_mem_hodgeClassSpaces
    (Y : SmoothProjectiveComplexVariety) :
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    DirectSum.of (fun r : ℕ => ↥((TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj
          (Opposite.op (TopCat.of Y.analyticPoint)))) 2
        (actualTangentFirstChernClassTC Y N) ∈ (hodgeClassSpaces Y).1.1 := by
  intro N
  letI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin N → ℂ) ∞ Y.analyticPoint)
  letI : SmoothOfRelativeDimension N Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let T : TopCat := TopCat.of Y.analyticPoint
  have hTanalyt : T = Y.analytification := rfl
  have hA : (hodgeClassSpaces Y).1.1 =
      complexifiedRationalHodgeClassSpace Y.analyticPoint
        (fun p : ℕ => (two_mul p).symm ▸ hodgeComponentULift (E := Fin N → ℂ) Y.analyticPoint p p) :=
    rfl
  let Y' := Y.over
  letI : Y'.left.Over (Spec ↧ℂ) := ⟨Y'.hom⟩
  letI : Smooth (Y'.left ↘ Spec ↧ℂ) := by
    change Smooth Y.structureMap
    infer_instance
  letI : SmoothOfRelativeDimension N (Y'.left ↘ Spec ↧ℂ) := by
    change SmoothOfRelativeDimension N Y.structureMap
    infer_instance
  let cotangent :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y'.left
  let tangent := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual cotangent
  have hTangentRank (x : Y'.left) : tangent.rank x = N := by
    have hCotangentRank :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply
        ℂ N x
    have hDualRank : cotangent.dual.rank x = cotangent.rank x := by
      obtain ⟨U, hx, σ, hσ, hI⟩ := cotangent.exists_generatingSections x
      let e : SheafOfModules.free (R := Y'.left.ringCatSheaf.over U) σ.I ≅
          cotangent.obj.over U := {
        hom := σ.π
        inv := @CategoryTheory.inv _ _ _ _ σ.π hσ
        hom_inv_id := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ σ.π hσ
        inv_hom_id := @CategoryTheory.IsIso.inv_hom_id _ _ _ _ σ.π hσ }
      let _ : MonoidalCategory (SheafOfModules (Y'.left.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalCategory (Y'.left.sheaf.over U)
      let _ : MonoidalClosed (SheafOfModules (Y'.left.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalClosed (Y'.left.sheaf.over U)
      let h : cotangent.dual.obj.over U ≅
          SheafOfModules.free (R := Y'.left.ringCatSheaf.over U) σ.I :=
        (SheafOfModules.overDualIso Y'.left.sheaf U cotangent.obj) ≪≫
          ((CategoryTheory.MonoidalClosed.internalHom).mapIso e.op).app
            (SheafOfModules.unit (Y'.left.ringCatSheaf.over U)) ≪≫
          TauCeti.SheafOfModules.dualFreeIso (R := Y'.left.sheaf.over U) σ.I
      let τ := SheafOfModules.GeneratingSections.equivOfIso h.symm
        (SheafOfModules.free.generatingSections
          (R := Y'.left.ringCatSheaf.over U) σ.I)
      have hτ : IsIso τ.π :=
        SheafOfModules.GeneratingSections.isIso_equivOfIso_π h.symm _
      have hτI : Finite τ.I := by
        rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I,
          SheafOfModules.free.generatingSections_I]
        infer_instance
      rw [cotangent.dual.rank_apply_eq_natCard hx τ,
        cotangent.rank_apply_eq_natCard hx σ,
        SheafOfModules.GeneratingSections.equivOfIso_apply_I,
        SheafOfModules.free.generatingSections_I]
    exact Eq.trans hDualRank hCotangentRank
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y'.left N :=
    ⟨tangent, (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff
      tangent N).2 hTangentRank⟩
  letI : SecondCountableTopology (ComplexPoint Y') :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology Y'
  let aZ : AlgebraicTopology.Singular.Cohomology ℤ T 2 :=
    algebraicVectorBundleFirstChernClass Y' N N E
  let b := (cochainModelComparison ℤ T 2).hom aZ
  let q := (integralCoefficientMap T 2).hom b
  let qLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv q
  let cLift := (rationalToComplexBettiCoefficients T).val.2.1 2 qLift
  let cReg := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom cLift
  have hComplex : cReg = complexIntegralClass T 2 aZ := rfl
  have hActual : actualTangentFirstChernClassTC Y N = cLift := by
    show (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).inv cReg = cLift
    exact Iso.hom_inv_id_apply _ _
  have hBridge : cReg = ((integerToComplexCohomology T 2).hom b) := by
    let E_C := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℂ T).1
    have hLeft : E_C.inv cReg = cLift := Iso.hom_inv_id_apply _ _
    let cC : ComplexShape ℕ := ComplexShape.up ℕ
    let GZQ := singularCoefficientChange (Int.castRingHom ℚ) T
    let GQC := singularCoefficientChange (algebraMap ℚ ℂ) T
    let GZC := singularCoefficientChange (Int.castRingHom ℂ) T
    let R_ZQ := ModuleCat.restrictScalars (Int.castRingHom ℚ)
    have hCochain : GZC.1.1 = CategoryTheory.CategoryStruct.comp GZQ.1.1
        ((R_ZQ.mapHomologicalComplex cC).map GQC.1.1) := by
      apply HomologicalComplex.hom_ext
      intro k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      have hy : y = y.down • (ULift.up 1 : ULift ℂ) := by
        apply ULift.ext
        exact (mul_one _).symm
      rw [hy, map_smul, map_smul]
      congr 1
      apply ULift.ext
      have h1 := GZC.2.1 k x σ
      have h2 : ((SSet.ιChainComplex (R := ModuleCat.of ℂ (ULift.{0} ℂ))
            (TopCat.toSSet.obj T) σ ≫
            ((CategoryTheory.CategoryStruct.comp GZQ.1.1
              ((R_ZQ.mapHomologicalComplex cC).map GQC.1.1)).f k |>.hom x :
              ((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℂ (ULift.{0} ℂ))).X k ⟶
                ModuleCat.of ℂ (ULift.{0} ℂ))).hom (ULift.up 1)).down =
          (algebraMap ℚ ℂ) ((Int.castRingHom ℚ)
            (((SSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ))
              (TopCat.toSSet.obj T) σ ≫ x).hom (ULift.up 1)).down)) := by
        have hInter := GZQ.2.1 k x σ
        have hQC := GQC.2.1 k ((GZQ.1.1.f k).hom x) σ
        exact hQC.trans (congrArg _ hInter)
      have hEqQ : (Int.castRingHom ℂ)
            (((SSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ))
              (TopCat.toSSet.obj T) σ ≫ x).hom (ULift.up 1)).down) =
          (algebraMap ℚ ℂ) ((Int.castRingHom ℚ)
            (((SSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ))
              (TopCat.toSSet.obj T) σ ≫ x).hom (ULift.up 1)).down)) := by simp
      exact h1.trans (hEqQ.trans h2.symm)
    have hRight : E_C.inv ((integerToComplexCohomology T 2).hom b) = cLift := by
      let E_Z := (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℤ T).1
      let E_Q := (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ T).1
      let D_ZU := T.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ))
      let D_QU := T.singularCochainComplex (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ))
      let D_CU := T.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ))
      have hsurj : Function.Surjective (D_ZU.homologyπ 2) :=
        (ModuleCat.epi_iff_surjective _).1 inferInstance
      obtain ⟨wZ, hwZ⟩ := hsurj (E_Z.inv b)
      have hLHS : E_C.inv ((integerToComplexCohomology T 2).hom b) =
          (GZC.1.2 2).hom (E_Z.inv b) := by
        rw [integerToComplexCohomology_apply]
        show E_C.inv (E_C.hom ((GZC.1.2 2).hom (E_Z.inv b))) =
          (GZC.1.2 2).hom (E_Z.inv b)
        exact Iso.hom_inv_id_apply _ _
      let R_ZC := ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)
      let R_QC := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
      let wCdirR := (HomologicalComplex.cyclesMap GZC.1.1 2).hom wZ
      let wCdir := ((D_CU.sc 2).mapCyclesIso R_ZC).hom.hom wCdirR
      have hLHSpi : (GZC.1.2 2).hom (E_Z.inv b) =
          D_CU.homologyπ 2 wCdir := by
        rw [GZC.2.2 2, ← hwZ]
        change (((D_CU.sc 2).mapHomologyIso R_ZC).hom.hom
          ((HomologicalComplex.homologyMap GZC.1.1 2).hom
            (D_ZU.homologyπ 2 wZ))) = D_CU.homologyπ 2 wCdir
        have hnat := congrArg (fun f => f.hom wZ)
          (HomologicalComplex.homologyπ_naturality GZC.1.1 2)
        change (HomologicalComplex.homologyMap GZC.1.1 2).hom
            (D_ZU.homologyπ 2 wZ) =
            (((R_ZC.mapHomologicalComplex cC).obj D_CU).homologyπ 2 wCdirR) at hnat
        rw [hnat]
        exact congrArg (fun f => f.hom wCdirR)
          (ShortComplex.homologyπ_comp_mapHomologyIso_hom
            (D_CU.sc 2) R_ZC)
      let wQr := (HomologicalComplex.cyclesMap GZQ.1.1 2).hom wZ
      let wQ := ((D_QU.sc 2).mapCyclesIso R_ZQ).hom.hom wQr
      let wCfR := (HomologicalComplex.cyclesMap GQC.1.1 2).hom wQ
      let wCf := ((D_CU.sc 2).mapCyclesIso R_QC).hom.hom wCfR
      have hQlift : qLift = D_QU.homologyπ 2 wQ := by
        show E_Q.inv ((integralCoefficientMap T 2).hom b) = D_QU.homologyπ 2 wQ
        unfold integralCoefficientMap
        let D_ZR := T.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        let wZreg := (HomologicalComplex.cyclesMap (singularCochainULiftIso ℤ T).1.hom 2).hom wZ
        have hb : b = D_ZR.homologyπ 2 wZreg := by
          have hEb : b = E_Z.hom (D_ZU.homologyπ 2 wZ) :=
            ((congrArg (fun f => E_Z.hom.hom f) hwZ).trans
              (Iso.inv_hom_id_apply E_Z b)).symm
          rw [hEb]
          have hEh : E_Z.hom = HomologicalComplex.homologyMap
              (singularCochainULiftIso ℤ T).1.hom 2 := rfl
          rw [hEh]
          exact congrArg (fun f => f.hom wZ)
            (HomologicalComplex.homologyπ_naturality
              (singularCochainULiftIso ℤ T).1.hom 2)
        rw [hb]
        let compI := (singularCochainULiftIso ℤ T).1.inv ≫ GZQ.1.1 ≫
          ((R_ZQ.mapHomologicalComplex cC).map (singularCochainULiftIso ℚ T).1.hom)
        let mapHomQ := (((T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ)).sc 2).mapHomologyIso R_ZQ).hom
        show E_Q.inv (mapHomQ ((HomologicalComplex.homologyMap compI 2).hom
          (D_ZR.homologyπ 2 wZreg))) = D_QU.homologyπ 2 wQ
        have hnatComp := congrArg (fun f => f.hom wZreg)
          (HomologicalComplex.homologyπ_naturality compI 2)
        have hnatComp' : (HomologicalComplex.homologyMap compI 2).hom
              (D_ZR.homologyπ 2 wZreg) =
            (((R_ZQ.mapHomologicalComplex cC).obj
              (T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ))).homologyπ 2
              ((HomologicalComplex.cyclesMap compI 2).hom wZreg)) := hnatComp
        rw [hnatComp']
        let D_QR := T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
        have hCyclesComp : (HomologicalComplex.cyclesMap compI 2).hom wZreg =
            (HomologicalComplex.cyclesMap
              ((R_ZQ.mapHomologicalComplex cC).map
                (singularCochainULiftIso ℚ T).1.hom) 2).hom wQr := by
          have hI1 : (((R_ZQ.mapHomologicalComplex cC).obj D_QR).iCycles 2
                ((HomologicalComplex.cyclesMap compI 2).hom wZreg)) =
              (compI.f 2).hom (D_ZR.iCycles 2 wZreg) :=
            congrArg (fun f => f.hom wZreg)
              (HomologicalComplex.cyclesMap_i compI 2)
          have hZreg : D_ZR.iCycles 2 wZreg =
              ((singularCochainULiftIso ℤ T).1.hom.f 2).hom (D_ZU.iCycles 2 wZ) :=
            congrArg (fun f => f.hom wZ)
              (HomologicalComplex.cyclesMap_i (singularCochainULiftIso ℤ T).1.hom 2)
          have hI2 : (((R_ZQ.mapHomologicalComplex cC).obj D_QR).iCycles 2
                ((HomologicalComplex.cyclesMap
                  ((R_ZQ.mapHomologicalComplex cC).map
                    (singularCochainULiftIso ℚ T).1.hom) 2).hom wQr)) =
              (((R_ZQ.mapHomologicalComplex cC).map
                (singularCochainULiftIso ℚ T).1.hom).f 2).hom
                (((R_ZQ.mapHomologicalComplex cC).obj D_QU).iCycles 2 wQr) :=
            congrArg (fun f => f.hom wQr)
              (HomologicalComplex.cyclesMap_i
                ((R_ZQ.mapHomologicalComplex cC).map
                  (singularCochainULiftIso ℚ T).1.hom) 2)
          have hQr : (((R_ZQ.mapHomologicalComplex cC).obj D_QU).iCycles 2 wQr) =
              (GZQ.1.1.f 2).hom (D_ZU.iCycles 2 wZ) :=
            congrArg (fun f => f.hom wZ)
              (HomologicalComplex.cyclesMap_i GZQ.1.1 2)
          have hComp : (compI.f 2).hom (D_ZR.iCycles 2 wZreg) =
              (((R_ZQ.mapHomologicalComplex cC).map
                (singularCochainULiftIso ℚ T).1.hom).f 2).hom
                (((R_ZQ.mapHomologicalComplex cC).obj D_QU).iCycles 2 wQr) := by
            rw [hZreg, hQr]
            simp only [compI, HomologicalComplex.comp_f, Category.comp_apply,
              ConcreteCategory.comp_apply]
            have hIso : (singularCochainULiftIso ℤ T).1.hom ≫
                (singularCochainULiftIso ℤ T).1.inv = 𝟙 _ := Iso.hom_inv_id _
            have hF : (((singularCochainULiftIso ℤ T).1.hom.f 2) ≫
                ((singularCochainULiftIso ℤ T).1.inv.f 2)) = 𝟙 _ := by
              rw [← HomologicalComplex.comp_f, hIso]
              exact HomologicalComplex.id_f _ _
            have hCancel : ∀ x, (((singularCochainULiftIso ℤ T).1.inv.f 2).hom
                  ((((singularCochainULiftIso ℤ T).1.hom.f 2).hom x))) = x := fun x =>
              congrArg (fun f => f.hom x) hF ▸ rfl
            rw [show ((ModuleCat.Hom.hom ((singularCochainULiftIso ℤ T).1.inv.f 2))
                  ((ModuleCat.Hom.hom ((singularCochainULiftIso ℤ T).1.hom.f 2))
                    (D_ZU.iCycles 2 wZ))) =
                D_ZU.iCycles 2 wZ from hCancel (D_ZU.iCycles 2 wZ)]
          have hIeq : (((R_ZQ.mapHomologicalComplex cC).obj D_QR).iCycles 2
                ((HomologicalComplex.cyclesMap compI 2).hom wZreg)) =
              (((R_ZQ.mapHomologicalComplex cC).obj D_QR).iCycles 2
                ((HomologicalComplex.cyclesMap
                  ((R_ZQ.mapHomologicalComplex cC).map
                    (singularCochainULiftIso ℚ T).1.hom) 2).hom wQr)) :=
            hI1.trans (hComp.trans hI2.symm)
          have hInj : Function.Injective
              ((((R_ZQ.mapHomologicalComplex cC).obj D_QR).iCycles 2).hom) :=
            (ModuleCat.mono_iff_injective _).mp inferInstance
          exact hInj hIeq
        rw [hCyclesComp]
        let wQreg := ((D_QR.sc 2).mapCyclesIso R_ZQ).hom
          ((HomologicalComplex.cyclesMap
            ((R_ZQ.mapHomologicalComplex cC).map
              (singularCochainULiftIso ℚ T).1.hom) 2).hom wQr)
        have hEq2 : mapHomQ ((((R_ZQ.mapHomologicalComplex cC).obj D_QR).homologyπ 2
              ((HomologicalComplex.cyclesMap
                ((R_ZQ.mapHomologicalComplex cC).map
                  (singularCochainULiftIso ℚ T).1.hom) 2).hom wQr))) =
            E_Q.hom (D_QU.homologyπ 2 wQ) := by
          have hLHS : mapHomQ ((((R_ZQ.mapHomologicalComplex cC).obj D_QR).homologyπ 2
                ((HomologicalComplex.cyclesMap
                  ((R_ZQ.mapHomologicalComplex cC).map
                    (singularCochainULiftIso ℚ T).1.hom) 2).hom wQr))) =
              D_QR.homologyπ 2 wQreg :=
            congrArg (fun f => f.hom ((HomologicalComplex.cyclesMap
                ((R_ZQ.mapHomologicalComplex cC).map
                  (singularCochainULiftIso ℚ T).1.hom) 2).hom wQr))
              (ShortComplex.homologyπ_comp_mapHomologyIso_hom
                (D_QR.sc 2) R_ZQ)
          have hRHS : E_Q.hom (D_QU.homologyπ 2 wQ) =
              D_QR.homologyπ 2 ((HomologicalComplex.cyclesMap
                (singularCochainULiftIso ℚ T).1.hom 2).hom wQ) := by
            have hEhQ : E_Q.hom = HomologicalComplex.homologyMap
                (singularCochainULiftIso ℚ T).1.hom 2 := rfl
            rw [hEhQ]
            exact congrArg (fun f => f.hom wQ)
              (HomologicalComplex.homologyπ_naturality
                (singularCochainULiftIso ℚ T).1.hom 2)
          have hCyclesQ : wQreg =
              (HomologicalComplex.cyclesMap
                (singularCochainULiftIso ℚ T).1.hom 2).hom wQ := by
            have hI1 : D_QR.iCycles 2 wQreg =
                (((R_ZQ.mapHomologicalComplex cC).map
                  (singularCochainULiftIso ℚ T).1.hom).f 2).hom
                  (D_QU.iCycles 2 wQ) := by
              have h1 : D_QR.iCycles 2 wQreg =
                  (((R_ZQ.mapHomologicalComplex cC).obj D_QR).iCycles 2
                    ((HomologicalComplex.cyclesMap
                      ((R_ZQ.mapHomologicalComplex cC).map
                        (singularCochainULiftIso ℚ T).1.hom) 2).hom wQr)) :=
                congrArg (fun f => f.hom
                  ((HomologicalComplex.cyclesMap
                    ((R_ZQ.mapHomologicalComplex cC).map
                      (singularCochainULiftIso ℚ T).1.hom) 2).hom wQr))
                  (CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles
                    (D_QR.sc 2) R_ZQ)
              have h2 : (((R_ZQ.mapHomologicalComplex cC).obj D_QR).iCycles 2
                    ((HomologicalComplex.cyclesMap
                      ((R_ZQ.mapHomologicalComplex cC).map
                        (singularCochainULiftIso ℚ T).1.hom) 2).hom wQr)) =
                  (((R_ZQ.mapHomologicalComplex cC).map
                    (singularCochainULiftIso ℚ T).1.hom).f 2).hom
                    (((R_ZQ.mapHomologicalComplex cC).obj D_QU).iCycles 2 wQr) :=
                congrArg (fun f => f.hom wQr)
                  (HomologicalComplex.cyclesMap_i
                    ((R_ZQ.mapHomologicalComplex cC).map
                      (singularCochainULiftIso ℚ T).1.hom) 2)
              have hQcoch : (((R_ZQ.mapHomologicalComplex cC).obj D_QU).iCycles 2 wQr) =
                  D_QU.iCycles 2 wQ :=
                (congrArg (fun f => f.hom wQr)
                  (CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles
                    (D_QU.sc 2) R_ZQ)).symm
              exact h1.trans (h2.trans (congrArg _ hQcoch))
            have hI2 : D_QR.iCycles 2
                  ((HomologicalComplex.cyclesMap
                    (singularCochainULiftIso ℚ T).1.hom 2).hom wQ) =
                ((singularCochainULiftIso ℚ T).1.hom.f 2).hom
                  (D_QU.iCycles 2 wQ) :=
              congrArg (fun f => f.hom wQ)
                (HomologicalComplex.cyclesMap_i
                  (singularCochainULiftIso ℚ T).1.hom 2)
            have hIeq : D_QR.iCycles 2 wQreg =
                D_QR.iCycles 2
                  ((HomologicalComplex.cyclesMap
                    (singularCochainULiftIso ℚ T).1.hom 2).hom wQ) :=
              hI1.trans hI2.symm
            have hInjQ : Function.Injective (D_QR.iCycles 2).hom :=
              (ModuleCat.mono_iff_injective _).mp inferInstance
            exact hInjQ hIeq
          rw [hLHS, hRHS, hCyclesQ]
        rw [hEq2]
        exact Iso.hom_inv_id_apply _ _
      have hC1 : cLift = (GQC.1.2 2).hom qLift := rfl
      have hC2 : (GQC.1.2 2).hom qLift = D_CU.homologyπ 2 wCf := by
        rw [GQC.2.2 2, hQlift]
        change (((D_CU.sc 2).mapHomologyIso R_QC).hom.hom
          ((HomologicalComplex.homologyMap GQC.1.1 2).hom
            (D_QU.homologyπ 2 wQ))) = D_CU.homologyπ 2 wCf
        have hnat := congrArg (fun f => f.hom wQ)
          (HomologicalComplex.homologyπ_naturality GQC.1.1 2)
        change (HomologicalComplex.homologyMap GQC.1.1 2).hom
            (D_QU.homologyπ 2 wQ) =
            (((R_QC.mapHomologicalComplex cC).obj D_CU).homologyπ 2 wCfR) at hnat
        rw [hnat]
        exact congrArg (fun f => f.hom wCfR)
          (ShortComplex.homologyπ_comp_mapHomologyIso_hom
            (D_CU.sc 2) R_QC)
      have hRHSpi : cLift = D_CU.homologyπ 2 wCf := hC1.trans hC2
      have hCycleEq : wCdir = wCf := by
        have hI1 : D_CU.iCycles 2 wCdir =
            (GZC.1.1.f 2).hom (D_ZU.iCycles 2 wZ) := by
          have h1 : D_CU.iCycles 2 wCdir =
              (((R_ZC.mapHomologicalComplex cC).obj D_CU).iCycles 2 wCdirR) :=
            congrArg (fun f => f.hom wCdirR)
              (CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles
                (D_CU.sc 2) R_ZC)
          exact h1.trans (congrArg (fun f => f.hom wZ)
            (HomologicalComplex.cyclesMap_i GZC.1.1 2))
        have hI2 : D_CU.iCycles 2 wCf =
            (GQC.1.1.f 2).hom (D_QU.iCycles 2 wQ) := by
          have h1 : D_CU.iCycles 2 wCf =
              (((R_QC.mapHomologicalComplex cC).obj D_CU).iCycles 2 wCfR) :=
            congrArg (fun f => f.hom wCfR)
              (CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles
                (D_CU.sc 2) R_QC)
          exact h1.trans (congrArg (fun f => f.hom wQ)
            (HomologicalComplex.cyclesMap_i GQC.1.1 2))
        have hIQ : D_QU.iCycles 2 wQ =
            (GZQ.1.1.f 2).hom (D_ZU.iCycles 2 wZ) := by
          have h1 : D_QU.iCycles 2 wQ =
              (((R_ZQ.mapHomologicalComplex cC).obj D_QU).iCycles 2 wQr) :=
            congrArg (fun f => f.hom wQr)
              (CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles
                (D_QU.sc 2) R_ZQ)
          exact h1.trans (congrArg (fun f => f.hom wZ)
            (HomologicalComplex.cyclesMap_i GZQ.1.1 2))
        have hComp : (GQC.1.1.f 2).hom (D_QU.iCycles 2 wQ) =
            (GZC.1.1.f 2).hom (D_ZU.iCycles 2 wZ) := by
          rw [hIQ]
          have hC := congrArg (fun f => (f.f 2).hom (D_ZU.iCycles 2 wZ)) hCochain
          exact hC.symm
        have hIeq : D_CU.iCycles 2 wCdir = D_CU.iCycles 2 wCf :=
          hI1.trans (hComp.symm.trans hI2.symm)
        have hInj : Function.Injective (D_CU.iCycles 2).hom :=
          (ModuleCat.mono_iff_injective _).mp inferInstance
        exact hInj hIeq
      rw [hLHS, hLHSpi, hCycleEq, hRHSpi]
    have hEq : E_C.inv cReg = E_C.inv ((integerToComplexCohomology T 2).hom b) := by
      rw [hLeft, hRight]
    have h1 : cReg = E_C.hom (E_C.inv cReg) := (Iso.inv_hom_id_apply E_C _).symm
    have h2 : ((integerToComplexCohomology T 2).hom b) =
        E_C.hom (E_C.inv ((integerToComplexCohomology T 2).hom b)) :=
      (Iso.inv_hom_id_apply E_C _).symm
    rw [h1, h2, hEq]
  have hRegHodge : cReg ∈ (deRhamClass (E := Fin N → ℂ) Y.analyticPoint).2 1 1 := by
    rw [hBridge]
    let Ldet := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant
      Y'.left N).obj E
    let Zdet := generalAnalyticLineBundle Y' Ldet
    have hZdet : Zdet.IsContMDiff 𝓘(ℂ, Fin N → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y' Ldet).1 N
    have hb : b = (cochainModelComparison ℤ T 2).hom
        (integralFirstChernClass N (ComplexPoint Y') Zdet.Fiber) := by
      change (cochainModelComparison ℤ T 2).hom aZ = _
      have haZ : aZ = algebraicVectorBundleFirstChernClass Y' N N E := rfl
      rw [haZ, algebraicVectorBundleFirstChernClass_def Y' N N E,
        algebraicLineBundleFirstChernClass_eq_integralFirstChernClass]
    rw [hb]
    exact lineBundle_chernClass_mem_hodge11 (ComplexPoint Y') Zdet hZdet
  let cLiftC : ↥(T.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) 2) := cLift
  have hULift : cLiftC ∈ hodgeComponentULift (E := Fin N → ℂ) Y.analyticPoint 1 1 := by
    unfold hodgeComponentULift
    refine Submodule.mem_map.mpr ⟨cReg, hRegHodge, ?_⟩
    exact Iso.hom_inv_id_apply _ _
  have hDiag : cLiftC ∈ ((two_mul 1).symm ▸
      hodgeComponentULift (E := Fin N → ℂ) Y.analyticPoint 1 1) := hULift
  rw [hA]
  let HQ : ℕ → Type := fun n => (TauCeti.singularCohomologyFunctor
    (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj
    (Opposite.op T)
  let HC : ℕ → Type := fun n => (TauCeti.singularCohomologyFunctor
    (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj
    (Opposite.op T)
  letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  let j : ∀ n, HQ n →ₗ[ℚ] HC n := fun n => (complexCoefficients Y.analyticPoint n).1.1
  let pure : ∀ p : ℕ, HodgeStructure.Pure (HQ (2 * p)) (2 * p) :=
    fun p => (pureHodgeStructureDegree Y p)
  let Hdg : ∀ p : ℕ, Submodule ℚ (HQ (2 * p)) :=
    fun p => HodgeStructure.Pure.hodgeClasses p (pure p)
  let component : ∀ p q : ℕ, Submodule ℂ (HC (p + q)) :=
    fun p q => hodgeComponentULift (E := Fin N → ℂ) Y.analyticPoint p q
  let diagonal : ∀ p : ℕ, Submodule ℂ (HC (2 * p)) :=
    fun p => (two_mul p).symm ▸ component p p
  have hHdg : Hdg 1 = ((diagonal 1).restrictScalars ℚ).comap (j 2) := by
    have hPiece := (pureHodgeStructureDegree_piece Y 1)
    exact pureHodgeClass_eq_inverseImage 1 (j 2) (diagonal 1) (pure 1) hPiece
  let qLiftHQ : HQ 2 := qLift
  have hJ : j 2 qLiftHQ = cLiftC := rfl
  have hQHodge : qLiftHQ ∈ Hdg 1 := by
    rw [hHdg]
    exact Submodule.mem_comap.mpr (by rw [hJ]; exact hDiag)
  show DirectSum.of HC 2 (actualTangentFirstChernClassTC Y N) ∈
    Submodule.span ℂ {z : DirectSum ℕ HC | ∃ (p : ℕ) (x : HQ (2 * p)),
      x ∈ ((diagonal p).restrictScalars ℚ).comap (j (2 * p)) ∧
      z = DirectSum.lof ℂ ℕ HC (2 * p) (j (2 * p) x)}
  apply Submodule.subset_span
  refine ⟨1, qLiftHQ, ?_, ?_⟩
  · rw [← hHdg]
    exact hQHodge
  · rw [hActual]
    exact congrArg (fun y => DirectSum.of HC 2 y) hJ.symm

end HodgeAtoms
