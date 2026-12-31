module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
public import HodgeAtoms.Nodes.def.concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.fundamental_sign_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.gysin_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_integral_projection
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.FundamentalClass
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import SymplecticGeometry.LinearAlgebra.Orientation.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import all TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import all TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular Manifold
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a compact complex manifold of dimension zero, the complex orientation gives the positive
point fundamental class: its augmentation in complex homology is one. -/
theorem coefficientFundamentalClass_complexChart_zero_epsilon
    (D : Type) [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ChartedSpace (Fin 0 → ℂ) D] [IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω D]
    [IsManifold 𝓘(ℂ, Fin 0 → ℂ) 1 D] [IsManifold 𝓘(ℝ, Fin 0 → ℂ) 1 D]
    [Subsingleton D] [Nonempty D] :
    letI := complexChartRealCharts 0 D
    (TopCat.of D).singularHomology₀ε (ModuleCat.of ℂ ℂ)
      (coefficientFundamentalClass ℂ 0 D (complexChartTauOrientationData 0 D)) = 1 := by
  letI : ChartedSpace (Fin 0 → ℝ) D := complexChartRealCharts 0 D
  obtain ⟨x⟩ := ‹Nonempty D›
  -- The complex orientation has positive tangent orientation at every point in dimension zero.
  have horient :
      (((TauCeti.complexManifoldOrientation (Fin 0 → ℂ) D).reindex
        (finCongr (show 2 * Module.finrank ℂ (Fin 0 → ℂ) = 0 by simp))).orientationAt x) =
      positiveOrientation := by
    have hfr : Module.finrank ℂ (Fin 0 → ℂ) = 0 := by simp
    have hcomp : TauCeti.complexOrientation (Fin 0 → ℂ) =
        Orientation.reindex ℝ (Fin 0 → ℂ)
          ((TauCeti.complexRealIndexEquiv 0).trans
            (finCongr (show 2 * Module.finrank ℂ (Fin 0 → ℂ) = 2 * 0 by rw [hfr])).symm)
          ((Pi.basisFun ℂ (Fin 0)).complexToReal).orientation := by
      have h1 := (Module.Basis.complexOrientation_eq_reindex (Pi.basisFun ℂ (Fin 0))
        (show 0 = Module.finrank ℂ (Fin 0 → ℂ) by simp)).symm
      rw [Orientation.reindex_trans, ← h1, ← Orientation.reindex_trans]
      have he : (finCongr (show 2 * Module.finrank ℂ (Fin 0 → ℂ) = 2 * 0 by rw [hfr])).trans
            (finCongr (show 2 * Module.finrank ℂ (Fin 0 → ℂ) = 2 * 0 by rw [hfr])).symm =
          Equiv.refl _ := by ext i; rfl
      rw [he]
      simp
    rw [TauCeti.orientationAt_reindex_complexManifoldOrientation, hcomp]
    change Orientation.reindex ℝ (Fin 0 → ℂ) _
        (Orientation.reindex ℝ (Fin 0 → ℂ) _
          ((Pi.basisFun ℂ (Fin 0)).complexToReal).orientation) = positiveOrientation
    rw [Module.Basis.orientation_isEmpty, ← Orientation.reindex_trans]
    exact Orientation.reindex_positiveOrientation _
  let hr : 2 * Module.finrank ℂ (Fin 0 → ℂ) = 0 := by simp
  let hd : Module.finrank ℝ (Fin 0 → ℂ) = 0 := by
    rw [Module.finrank_pi_fintype]
    simp
  let oOri : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 0 → ℂ) D (Fin 0) :=
    (TauCeti.complexManifoldOrientation (Fin 0 → ℂ) D).reindex (finCongr hr)
  let oZero : TauCeti.HomologicalOrientation D (Fin 0 → ℂ) 0 :=
    oOri.toHomologicalOrientationOfZeroDim
  have hfundZero : oZero.fundamentalClass hd =
      (TauCeti.singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) x).hom
        (1 : ULift.{0} ℤ) := by
    have h := TauCeti.Manifold.Orientation.fundamentalClass_toHomologicalOrientationOfZeroDim_of_subsingleton
      oOri x
    simpa [oZero, oOri, hr, horient] using h
  let oD : TauCeti.HomologicalOrientation D (Fin (2 * 0) → ℝ) (2 * 0) :=
    complexChartTauOrientationData 0 D
  have hrelZero (y : D) :
      (relativeHomologyProjection ℤ (pointComplementPair y) 0).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of D) 0).hom (oZero.fundamentalClass hd)) =
      chartLocalClass 0 (chartAt (Fin 0 → ℂ) y) y (mem_chart_source _ y) := by
    have key : ∀ z : ((TopCat.toSSet.obj (TopCat.of D)).homology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 0 : ModuleCat.{0} ℤ),
        (relativeHomologyProjection ℤ (pointComplementPair y) 0).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of D) 0).hom z) =
        (relativeHomologyULiftIntegralIso (pointComplementPair y) 0).hom
          (TauCeti.singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) y 0 z) := by
      intro z
      refine (ConcreteCategory.congr_hom
        (proper_degree_integral_projection (pointComplementPair y) 0) z).trans ?_
      exact congrArg (relativeHomologyULiftIntegralIso (pointComplementPair y) 0).hom
        (TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) y z).symm
    rw [key]
    rw [TauCeti.HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
    simpa [oZero, oOri, hr] using localClass_complexManifoldOrientation_zero D hr y
  have hrelD (y : D) :
      (relativeHomologyProjection ℤ (pointComplementPair y) 0).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of D) 0).hom
          (oD.fundamentalClass (Module.finrank_fin_fun ℝ))) =
      chartLocalClass 0 (chartAt (Fin 0 → ℂ) y) y (mem_chart_source _ y) :=
    complexChartTauOrientationData_spec 0 D y (chartAt (Fin 0 → ℂ) y)
      (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source _ y)
  have hIntEq : oZero.fundamentalClass hd =
      oD.fundamentalClass (Module.finrank_fin_fun ℝ) := by
    refine eq_fundamentalClass_of_relativeHomologyProjection (n := 0) oD
      (oZero.fundamentalClass hd) ?_
    intro y
    rw [hrelZero y, hrelD y]
  have hfundIntD : oD.fundamentalClass (Module.finrank_fin_fun ℝ) =
      (TauCeti.singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) x).hom
        (1 : ULift.{0} ℤ) := hIntEq.symm.trans hfundZero
  let ρ : ℤ →+* ℂ := Int.castRingHom ℂ
  let res : ModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars ρ
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let R : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ
  let coeff : Z ⟶ res.obj R := ModuleCat.uliftUnitToRestrictScalars ρ
  let T : TopCat.{0} := TopCat.of D
  let xT : T := x
  let X0 : SSet.{0} := TopCat.toSSet.obj T
  let s0 : X0.obj (Opposite.op (SimplexCategory.mk 0)) :=
    TopCat.toSSetObj₀Equiv.symm x
  -- Coefficient change carries the positive point class to the positive point class.
  have hNatCoeff : TauCeti.singularHomology₀Section Z xT ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map coeff).app T =
      coeff ≫ TauCeti.singularHomology₀Section (res.obj R) xT := by
    rw [TauCeti.singularHomology₀Section_def (R := Z) (X := T) (x := xT),
      TauCeti.singularHomology₀Section_def (R := res.obj R) (X := T) (x := xT),
      SSet.ιHomology₀_def, SSet.ιHomology₀_def]
    let φ : X0.chainComplex Z ⟶ X0.chainComplex (res.obj R) :=
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).map coeff).app T
    change (X0.chainComplex Z).liftCycles (X0.ιChainComplex s0) 0 (by simp) (by simp) ≫
        ((X0.chainComplex Z).homologyπ 0 ≫ HomologicalComplex.homologyMap φ 0) =
      coeff ≫ (X0.chainComplex (res.obj R)).liftCycles (X0.ιChainComplex s0) 0 (by simp) (by simp) ≫
        (X0.chainComplex (res.obj R)).homologyπ 0
    rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono ((X0.chainComplex (res.obj R)).iCycles 0)).1
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i]
    change Limits.Sigma.ι (fun _ : X0.obj (Opposite.op (SimplexCategory.mk 0)) => Z) s0 ≫
        Limits.Sigma.map (fun _ => coeff) =
      coeff ≫ Limits.Sigma.ι (fun _ : X0.obj (Opposite.op (SimplexCategory.mk 0)) => res.obj R) s0
    exact Limits.colimit.ι_map _ _
  have hNatRes : res.map (TauCeti.singularHomology₀Section R xT) ≫
      (res.singularHomologyFunctorObjCompIso R 0).hom.app T =
      TauCeti.singularHomology₀Section (res.obj R) xT := by
    rw [TauCeti.singularHomology₀Section_def (R := R) (X := T) (x := xT),
      TauCeti.singularHomology₀Section_def (R := res.obj R) (X := T) (x := xT),
      SSet.ιHomology₀_def, SSet.ιHomology₀_def, Functor.singularHomologyFunctorObjCompIso_hom_app]
    let K := X0.chainComplex R
    let ψ : (res.mapHomologicalComplex (.down ℕ)).obj K ⟶ X0.chainComplex (res.obj R) :=
      (Functor.singularChainComplexFunctorObjCompMapIso res R).hom.app T
    have hπ : res.map (K.homologyπ 0) ≫
        (Functor.mapHomologicalComplexCompHomologyFunctorIso res (.down ℕ) 0).inv.app K =
        ((K.sc 0).mapCyclesIso res).inv ≫
          ((res.mapHomologicalComplex (.down ℕ)).obj K).homologyπ 0 := by
      have hhom : ((res.mapHomologicalComplex (.down ℕ)).obj K).homologyπ 0 ≫
          (Functor.mapHomologicalComplexCompHomologyFunctorIso res (.down ℕ) 0).hom.app K =
          ((K.sc 0).mapCyclesIso res).hom ≫ res.map (K.homologyπ 0) := by
        rw [Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
        exact (K.sc 0).homologyπ_mapHomologyIso_hom res
      apply (cancel_mono
        ((Functor.mapHomologicalComplexCompHomologyFunctorIso res (.down ℕ) 0).hom.app K)).1
      rw [Category.assoc, Iso.inv_hom_id_app]
      dsimp only [Functor.comp_obj, HomologicalComplex.homologyFunctor_obj]
      rw [Category.comp_id, Category.assoc, hhom, Iso.inv_hom_id_assoc]
    change res.map (K.liftCycles (X0.ιChainComplex s0) 0 (by simp) (by simp) ≫ K.homologyπ 0) ≫
        ((Functor.mapHomologicalComplexCompHomologyFunctorIso res (.down ℕ) 0).inv.app K ≫
          HomologicalComplex.homologyMap ψ 0) = _
    rw [res.map_comp, Category.assoc, ← Category.assoc (res.map (K.homologyπ 0)), hπ,
      Category.assoc, HomologicalComplex.homologyπ_naturality,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono ((X0.chainComplex (res.obj R)).iCycles 0)).1
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
    have hi : ((K.sc 0).mapCyclesIso res).inv ≫
        ((res.mapHomologicalComplex (.down ℕ)).obj K).iCycles 0 =
        res.map (K.iCycles 0) := by
      change ((K.sc 0).mapCyclesIso res).inv ≫ ((K.sc 0).map res).iCycles =
        res.map (K.sc 0).iCycles
      rw [Iso.inv_comp_eq]
      exact ((K.sc 0).mapCyclesIso_hom_iCycles res).symm
    rw [← Category.assoc ((K.sc 0).mapCyclesIso res).inv, hi, ← res.map_comp_assoc,
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
    exact SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f X0 res s0
  have hNatResInv : TauCeti.singularHomology₀Section (res.obj R) xT ≫
      (res.singularHomologyFunctorObjCompIso R 0).inv.app T =
      res.map (TauCeti.singularHomology₀Section R xT) := by
    rw [← hNatRes, Category.assoc]
    have h := (res.singularHomologyFunctorObjCompIso R 0).hom_inv_id_app T
    dsimp only [Functor.comp_obj] at h
    rw [h, Category.comp_id]
  have hComp : TauCeti.singularHomology₀Section Z xT ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map coeff).app T ≫
      (res.singularHomologyFunctorObjCompIso R 0).inv.app T ≫
      res.map (T.singularHomology₀ε R) = coeff := by
    calc
      TauCeti.singularHomology₀Section Z xT ≫
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map coeff).app T ≫
            ((res.singularHomologyFunctorObjCompIso R 0).inv.app T ≫
              res.map (T.singularHomology₀ε R))) =
          (TauCeti.singularHomology₀Section Z xT ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map coeff).app T) ≫
            ((res.singularHomologyFunctorObjCompIso R 0).inv.app T ≫
              res.map (T.singularHomology₀ε R)) := by simp only [Category.assoc]
      _ = (coeff ≫ TauCeti.singularHomology₀Section (res.obj R) xT) ≫
            ((res.singularHomologyFunctorObjCompIso R 0).inv.app T ≫
              res.map (T.singularHomology₀ε R)) := by rw [hNatCoeff]
      _ = coeff ≫ (TauCeti.singularHomology₀Section (res.obj R) xT ≫
            ((res.singularHomologyFunctorObjCompIso R 0).inv.app T ≫
              res.map (T.singularHomology₀ε R))) := by simp only [Category.assoc]
      _ = coeff ≫ ((TauCeti.singularHomology₀Section (res.obj R) xT ≫
            (res.singularHomologyFunctorObjCompIso R 0).inv.app T) ≫
              res.map (T.singularHomology₀ε R)) := by simp only [Category.assoc]
      _ = coeff ≫ (res.map (TauCeti.singularHomology₀Section R xT) ≫
              res.map (T.singularHomology₀ε R)) := by rw [hNatResInv]
      _ = coeff ≫ res.map (TauCeti.singularHomology₀Section R xT ≫
              T.singularHomology₀ε R) := by rw [← res.map_comp]
      _ = coeff := by
            rw [TauCeti.singularHomology₀Section_singularHomology₀ε, res.map_id,
              Category.comp_id]
  have heval := congrArg (fun f => f.hom (ULift.up 1)) hComp
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at heval
  have hcoeff1 : coeff.hom (ULift.up 1) = (1 : ℂ) := by
    change (ModuleCat.uliftUnitToRestrictScalars ρ).hom (ULift.up 1) = (1 : ℂ)
    rw [ModuleCat.uliftUnitToRestrictScalars_apply]
    change ((Int.castRingHom ℂ) (1 : ℤ) : ℂ) = (1 : ℂ)
    simp
  have hfundOver : coefficientFundamentalClass ℂ 0 D (complexChartTauOrientationData 0 D) =
      T.restrictScalarsHomologyMap ρ coeff 0
        ((TauCeti.singularHomology₀Section Z xT).hom (1 : ULift.{0} ℤ)) := by
    change (oD.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℂ) = _
    rw [TauCeti.HomologicalOrientation.fundamentalClassOver_def, hfundIntD]
  rw [hfundOver]
  change (T.singularHomology₀ε R).hom
    ((TauCeti.singularHomology₀Section Z xT ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map coeff).app T ≫
      (res.singularHomologyFunctorObjCompIso R 0).inv.app T).hom (1 : ULift.{0} ℤ)) = 1
  exact heval.trans hcoeff1

end HodgeAtoms
