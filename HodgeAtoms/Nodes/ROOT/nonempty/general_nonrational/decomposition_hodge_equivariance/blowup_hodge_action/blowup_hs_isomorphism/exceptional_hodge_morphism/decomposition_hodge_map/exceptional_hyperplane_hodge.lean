module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.line_bundle_type_11
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Algebra.Homology.Bifunctor.Basic
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The first Chern class of an algebraic line bundle on a smooth projective complex variety lies in `H^{1,1}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.exceptional_hyperplane_hodge"]
theorem exceptional_hyperplane_hodge
    (D : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [SmoothOfRelativeDimension d D.hom] [IsProjective D.hom]
    [T2Space (ComplexPoint D)] [SecondCountableTopology (ComplexPoint D)]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint D)] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint D)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf D.left) :
    complexIntegralClass (TopCat.of (ComplexPoint D)) 2 (algebraicLineBundleFirstChernClass D d L) ∈
      (deRhamClass (E := Fin d → ℂ) (ComplexPoint D)).2 1 1 := by
  let T : TopCat := TopCat.of (ComplexPoint D)
  let aZ : AlgebraicTopology.Singular.Cohomology ℤ T 2 :=
    algebraicLineBundleFirstChernClass D d L
  let b := (cochainModelComparison ℤ T 2).hom aZ
  let q := (integralCoefficientMap T 2).hom b
  let qLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv q
  let cLift := (rationalToComplexBettiCoefficients T).val.2.1 2 qLift
  let cReg := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom cLift
  have hComplex : cReg = complexIntegralClass T 2 aZ := rfl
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
            simp only [compI, HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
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
  have hZ : (generalAnalyticLineBundle D L).IsContMDiff
      𝓘(ℂ, Fin d → ℂ) ω := by
    classical
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let g : ∀ i j : t.I, Γ(D.left, t.X i ⊓ t.X j)ˣ := fun i j =>
      (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul L.obj
        (t.iso i) (t.iso j) (TopologicalSpace.Opens.infLELeft (t.X i) (t.X j))
          (TopologicalSpace.Opens.infLERight (t.X i) (t.X j))).exists.choose
    apply generalAnalyticLineBundle_holomorphic_gluing D d t.I t.X
      (fun i j => (g i j : Γ(D.left, t.X i ⊓ t.X j))) (generalAnalyticLineBundle D L)
    · intro i
      exact generalAnalyticLineBundle_baseSet D L i
    · intro i j z
      rw [generalAnalyticLineBundle_eq D L]
      rfl
  have hRegHodge : cReg ∈ (deRhamClass (E := Fin d → ℂ) (ComplexPoint D)).2 1 1 := by
    rw [hBridge]
    exact lineBundle_chernClass_mem_hodge11 (ComplexPoint D)
      (generalAnalyticLineBundle D L) hZ
  rwa [hComplex] at hRegHodge

end HodgeAtoms
