module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.integral_class_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.rational_gysin
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_hodge_ring_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_primary_fixed

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The full origin of the center mirror map in powers of 𝔮^(-1/(r−1)).
Every coefficient, in every center summand of the blowup decomposition, is
fixed by all complex Hodge-group points. The pole and constant term retain
the unit translation and the geometric branch class respectively. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_mirror_origins_fixed"]
theorem centerMirrorOriginsFixed
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N
      frame.basis one frame.degree P) :
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom :=
      cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    let hj (j : Fin (r - 1)) : HC :=
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (masterCenterBranchShift X I r hr codimension j)
    let unitShift (j : Fin (r - 1)) : HC := (((r : ℂ) - 1) * lambdaPhase r j.val) • (1 : HC)
    let eta (j : Fin (r - 1)) (k : ℤ) :=
      (if k = 0 then hj j else 0) + (P.center j).primary (0, k) 0 -
        (if k = -1 then unitShift j else 0)
    (∀ (j : Fin (r - 1)) (k : ℤ) (l : Fin (r - 1)), embedZ l (eta j k) ∈ fixed) ∧
      ∀ j : Fin (r - 1), eta j (-1) = -unitShift j ∧ eta j 0 = hj j ∧
        ∀ k, k < -1 → eta j k = 0 := by
  intro cn YB HB VB fixed dec YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ hj unitShift
  let : AlgebraicGeometry.IsIntegral YZ.left := ‹AlgebraicGeometry.IsIntegral I.subscheme›
  let : Smooth YZ.hom := SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ X.over.hom)
  let : IsProjective YZ.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  let : FiniteDimensional ℚ VZ := (componentwiseBettiHodgeFacts YZ).1
  /- Reduction: an element of HC whose Betti representative is a complex
  scalar multiple of a rational class on the center is sent into `fixed`
  provided the underlying rational class has support on the diagonal Hodge
  pieces. -/
  have key : ∀ (l : Fin (r - 1)) (v : HC) (c : ℂ) (x' : VC),
      (eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v)
        = c • ((1 : ℂ) ⊗ₜ[ℚ] x') →
      ((1 : ℂ) ⊗ₜ[ℚ] (pullZ x')) ∈ ⨆ p : ℤ,
        (smoothProjectiveBettiHodgeStructure YZ).piece (p, p) →
      embedZ l v ∈ fixed := by
    intro l v c x' hc hmem
    rw [Offline.mem_hodgeGroupComplexFixedSubspace_iff]
    intro g
    obtain ⟨χX, χZ, -, -, hBg⟩ := (blowupHodgeAction X.over.hom n r I hr hrn).2.2
    obtain ⟨-, hDecZ, -, -, hPresZ, -, -⟩ := hBg g
    obtain ⟨-, -, -, -, hFix⟩ := hPresZ
    dsimp only [embedZ]
    rw [hc]
    simp only [map_smul]
    congr 1
    have hdecomp : (decZ l).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] x') =
        (dec ∘ₗ LinearMap.inr ℚ _ (Fin (r - 1) → VZ) ∘ₗ
          LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l).baseChange ℂ
          ((1 : ℂ) ⊗ₜ[ℚ] (pullZ x')) := by
      simp only [decZ, LinearMap.baseChange_tmul, LinearMap.comp_apply]
      rfl
    rw [hdecomp]
    have htmem : ((1 : ℂ) ⊗ₜ[ℚ] (pullZ x')) ∈
        Offline.hodgeGroupComplexFixedSubspace VZ
          (smoothProjectiveBettiHodgeStructure YZ) :=
      (hFix.1 (pullZ x')).2 hmem
    have hfix2 : ⇑(hodgeGroupComplexPointActionHom VZ
        (smoothProjectiveBettiHodgeStructure YZ)
        (g ≫ (Grp.forget _).map χZ))
        ((1 : ℂ) ⊗ₜ[ℚ] (pullZ x')) = (1 : ℂ) ⊗ₜ[ℚ] (pullZ x') :=
      hFix.2 _ htmem
    have hequiv := LinearMap.congr_fun (hDecZ l) ((1 : ℂ) ⊗ₜ[ℚ] (pullZ x'))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hequiv
    exact hequiv.trans (congrArg _ hfix2)
  refine ⟨?_, ?_⟩
  · intro j k l
    change embedZ l ((if k = 0 then hj j else 0) + (P.center j).primary (0, k) 0 -
      (if k = -1 then unitShift j else 0)) ∈ fixed
    have hnonpos := GeometricFourierUnitFactorization.center_primary_eq_zero_of_nonpos
      X I r hr codimension g frame one P hP j
    have hU : embedZ l (unitShift j) ∈ fixed := by
      rw [Offline.mem_hodgeGroupComplexFixedSubspace_iff]
      intro pt
      obtain ⟨σ, hσZ, -⟩ := centerHodgeActionAlgEquiv X I n r hr hrn codimension pt
      rw [hσZ l (unitShift j)]
      congr 1
      dsimp only [unitShift]
      rw [map_smul, map_one]
    have hH : embedZ l (hj j) ∈ fixed := by
      let : AlgebraicGeometry.IsIntegral YZ.left := ‹AlgebraicGeometry.IsIntegral I.subscheme›
      let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
      let : IsProjective X.over.hom := X.projective
      let : Smooth X.over.hom := SmoothOfRelativeDimension.smooth (n := n) (f := X.over.hom)
      let : Smooth YZ.hom := SmoothOfRelativeDimension.smooth (n := n - r)
        (f := I.subschemeι ≫ X.over.hom)
      let : SmoothOfRelativeDimension cn.2.2.1 YZ.hom := cn.2.2.2.1
      let : T2Space (ComplexPoint YZ) := cn.2.2.2.2.2.2.2.2.1
      let : SecondCountableTopology (ComplexPoint YZ) := cn.2.2.2.2.2.2.2.2.2.1
      let : IsProjective YZ.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
      let : ∀ U : TopologicalSpace.Opens (ComplexPoint YZ), ParacompactSpace U :=
        AlgebraicGeometry.ComplexPoint.openParacompactSpace YZ
      obtain ⟨c, L, hc⟩ :=
        fourierInitialConstants_snd_exists_lineBundle X.over I cn.2.2.1 r j.val hr
          cn.2.2.2.2.1 cn.2.2.2.2.2.1
      let a : AlgebraicTopology.Singular.Cohomology ℤ TC 2 :=
        HodgeAtoms.algebraicLineBundleFirstChernClass YZ cn.2.2.1 L
      have e : isoZ = 𝟙 TZ :=
        (masterCenterNormalData_inducedTopCat_id X I r hr codimension).1
      have hφ : TopCat.ofHom (Point.continuousMap cn.2.1.hom) =
          𝟙 (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) :=
        (masterCenterNormalData_inducedTopCat_id X I r hr codimension).2
      have hj1 : hj j = DirectSum.of
          (fun n => ↥(TC.singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) 2
          (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
            cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2 := by
        have hjd : hj j = ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (masterCenterBranchShift X I r hr codimension j) := rfl
        rw [hjd, masterCenterBranchShift_def]
        dsimp only []
        apply DFinsupp.ext
        intro m
        show ((ordinaryCohomologyPullback ℂ
            (TopCat.ofHom (Point.continuousMap cn.2.1.hom)).hom)
          (DirectSum.of
            (fun n => ↥((TopCat.of
              (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) 2
            (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
              cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2)) m =
          (DirectSum.of
            (fun n => ↥(TC.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) 2
            (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
              cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2) m
        rw [Stack.ordinaryCohomologyPullback_apply, hφ]
        have hidmap : (ConcreteCategory.hom (TopCat.singularCohomologyMap
              (𝟙 (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))) m)) =
            LinearMap.id :=
          congrArg ConcreteCategory.hom
            (TopCat.singularCohomologyMap_id (k := ℂ) (R := ModuleCat.of ℂ ℂ)
              (M := ModuleCat.of ℂ ℂ) _ m)
        exact LinearMap.congr_fun hidmap _
      have hj2 : hj j = c • DirectSum.of
          (fun n => ↥(TC.singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) 2
          (complexIntegralClass TC 2 a) := by
        rw [hj1, hc]
        exact map_smul (DirectSum.lof ℂ ℕ
          (fun n => ↥(TC.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) 2)
          c (complexIntegralClass TC 2 a)
      have htr : ((eulerBettiComparison cn.1).trans
            (complexBettiToTauCeti TC))
            ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) 2
              (integralToRationalCohomology TC 2 a)) =
          DirectSum.lof ℂ ℕ
            (fun k => ↥(TC.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2
            (complexIntegralClass TC 2 a) := by
        have h := eulerBettiComparison_integral_class_transport cn.1 a
        dsimp only [] at h
        exact h
      have hSym : (eulerBettiComparison cn.1).symm
            ((complexBettiToTauCeti TC).symm (hj j)) =
          c • ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) 2
            (integralToRationalCohomology TC 2 a)) := by
        have e2 : (eulerBettiComparison cn.1).symm
              ((complexBettiToTauCeti TC).symm (hj j)) =
              (((eulerBettiComparison cn.1).trans
                (complexBettiToTauCeti TC)).symm) (hj j) := rfl
        rw [e2, LinearEquiv.symm_apply_eq, map_smul, htr, hj2]
        rfl
      have hpull : pullZ (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) 2
            (integralToRationalCohomology TC 2 a)) =
          DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TZ k) 2
            (integralToRationalCohomology TZ 2 a) := by
        have h2 : cohomologyMap ℤ 2 isoZ a = a := by
          rw [e]
          exact LinearMap.congr_fun (AlgebraicTopology.Singular.cohomologyMap_id ℤ TZ 2) a
        dsimp only [pullZ]
        rw [DirectSum.lmap_lof, cohomologyMap_integralToRationalCohomology isoZ 2 a, h2]
      have hmem : ((1 : ℂ) ⊗ₜ[ℚ]
            (pullZ (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) 2
              (integralToRationalCohomology TC 2 a)))) ∈
          ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure YZ).piece (p, p) := by
        rw [hpull]
        exact Submodule.mem_iSup_of_mem (1 : ℤ)
          (lineBundleFirstChernPiece YZ cn.2.2.1 L)
      exact key l (hj j) c _ hSym hmem
    have hP_fixed : embedZ l ((P.center j).primary (0, k) 0) ∈ fixed :=
      centerPrimaryOriginFixed X I n r hr hrn codimension g frame one hOne P hP j k l
    by_cases hk0 : k = 0
    · subst hk0
      have hp0 : (P.center j).primary (0, (0 : ℤ)) 0 = 0 := hnonpos 0 le_rfl
      have hEq : (if (0 : ℤ) = 0 then hj j else 0) + (P.center j).primary (0, (0 : ℤ)) 0 -
          (if (0 : ℤ) = -1 then unitShift j else 0) = hj j := by simp [hp0]
      rw [hEq]; exact hH
    by_cases hk1 : k = -1
    · subst hk1
      have hp1 : (P.center j).primary (0, (-1 : ℤ)) 0 = 0 := hnonpos (-1) (by norm_num)
      have hEq : (if (-1 : ℤ) = 0 then hj j else 0) + (P.center j).primary (0, (-1 : ℤ)) 0 -
          (if (-1 : ℤ) = -1 then unitShift j else 0) = -unitShift j := by simp [hp1]
      rw [hEq]
      have hemb_neg : embedZ l (-unitShift j) = -embedZ l (unitShift j) := by
        simp only [embedZ, map_neg]
      rw [hemb_neg]
      exact Submodule.neg_mem fixed hU
    rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · have hpk : (P.center j).primary (0, k) 0 = 0 := hnonpos k (by omega)
      have hnk0 : k ≠ 0 := by omega
      have hnk1 : k ≠ -1 := by omega
      have hEq : (if k = 0 then hj j else 0) + (P.center j).primary (0, k) 0 -
          (if k = -1 then unitShift j else 0) = 0 := by simp [hpk, hnk0, hnk1]
      rw [hEq]
      exact fixed.zero_mem
    · have hnk0 : k ≠ 0 := by omega
      have hnk1 : k ≠ -1 := by omega
      have hEq : (if k = 0 then hj j else 0) + (P.center j).primary (0, k) 0 -
          (if k = -1 then unitShift j else 0) = (P.center j).primary (0, k) 0 := by
        simp [hnk0, hnk1]
      rw [hEq]; exact hP_fixed
  · intro j
    have hnonpos := GeometricFourierUnitFactorization.center_primary_eq_zero_of_nonpos
      X I r hr codimension g frame one P hP j
    refine ⟨?_, ?_, ?_⟩
    · change (if (-1 : ℤ) = 0 then hj j else 0) + (P.center j).primary (0, (-1 : ℤ)) 0 -
        (if (-1 : ℤ) = -1 then unitShift j else 0) = -unitShift j
      simp [hnonpos (-1) (by norm_num)]
    · change (if (0 : ℤ) = 0 then hj j else 0) + (P.center j).primary (0, (0 : ℤ)) 0 -
        (if (0 : ℤ) = -1 then unitShift j else 0) = hj j
      simp [hnonpos 0 le_rfl]
    · intro k hk
      change (if k = 0 then hj j else 0) + (P.center j).primary (0, k) 0 -
        (if k = -1 then unitShift j else 0) = 0
      have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ -1 := by omega
      simp [hnonpos k (by omega), hk0, hk1]

end HodgeAtoms
