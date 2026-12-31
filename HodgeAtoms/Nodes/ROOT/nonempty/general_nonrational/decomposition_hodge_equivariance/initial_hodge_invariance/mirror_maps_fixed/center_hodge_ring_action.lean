module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.comparison_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_algebraic_chern_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.complexification
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Closed formula for `complexBettiToTauCeti ∘ eulerBettiComparison` on `1 ⊗ a`: it applies the
rational cochain-model comparison and then rational-to-complex cohomology coefficient change
degree by degree. -/
theorem compareZ_one_tmul (Y : SmoothProjectiveComplexVariety)
    (a : ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) d : Type)) :
    let T := TopCat.of (ComplexPoint Y.over)
    (complexBettiToTauCeti T) (eulerBettiComparison Y ((1 : ℂ) ⊗ₜ[ℚ] a)) =
      DirectSum.map (rationalToComplexCohomology T)
        (DirectSum.map (fun m => (rationalCohomologyTauCetiEquiv T m).toAddMonoidHom) a) := by
  intro T
  rw [complexBettiToTauCeti_eulerBettiComparison_one_tmul Y (fun _ : Unit => a) (),
    bulkCorrelatorInsertion_eq_def]
  refine DirectSum.induction_on a ?_ ?_ ?_
  · simp only [map_zero]; rfl
  · intro m x
    rw [DirectSum.map_of, DirectSum.map_of, DirectSum.map_of]
    refine congrArg
      (DirectSum.of (fun i => ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) T i)) m) ?_
    have hcoeff := (rationalToComplexBettiCoefficients T).2.2.1 m
    have hQ := actualComplexPointSingularCohomologyULiftIso_eq_mapIso Y.over ℚ m
    have hC := actualComplexPointSingularCohomologyULiftIso_eq_mapIso Y.over ℂ m
    change (actualComplexPointSingularCohomologyULiftIso Y.over ℂ m).hom.hom
        (((rationalToComplexBettiCoefficients T).1.2.1 m).hom
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ m).inv.hom
            (rationalCohomologyTauCetiEquiv T m x))) =
      rationalToComplexCohomology T m (rationalCohomologyTauCetiEquiv T m x)
    rw [rationalToComplexCohomology_apply T m, hQ, hC, hcoeff]
    rfl
  · intro x₁ x₂ h₁ h₂
    simp only [map_add, h₁, h₂]; rfl

/-- Every complex point of the blowup Hodge group acts on the complex cohomology ring `HC` of the
center as a `ℂ`-algebra automorphism intertwining `embedZ l` (for every `l : Fin (r - 1)`) and
fixing all Chern classes `c₁(N), ..., c_r(N)` of the center normal bundle. -/
theorem centerHodgeActionAlgEquiv
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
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
    ∀ pt : ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1)).X),
      ∃ σ : HC ≃ₐ[ℂ] HC,
        (∀ (l : Fin (r - 1)) (v : HC),
          hodgeGroupComplexPointActionHom VB HB pt (embedZ l v) = embedZ l (σ v)) ∧
        ∀ i : Fin r,
          σ (algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
              (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) =
            algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
              (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)) := by
  intro cn YB
  let : IsProjective X.over.hom := X.projective
  let : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  let : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  intro HB VB
  let : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  intro dec YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ pt
  let : IsProjective YZ.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  let : Smooth YZ.hom := SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ X.over.hom)
  let HZ := smoothProjectiveBettiHodgeStructure YZ
  let : FiniteDimensional ℚ VZ := (componentwiseBettiHodgeFacts YZ).1
  obtain ⟨χX, χZ, -, -, hpt⟩ := (blowupHodgeAction X.over.hom n r I hr hrn).2.2
  obtain ⟨-, hDecZ, -, -, hPresZ, -, -⟩ := hpt pt
  let gZ : (ℂ ⊗[ℚ] VZ) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VZ) :=
    hodgeGroupComplexPointActionHom VZ HZ (pt ≫ (Grp.forget _).map χZ)
  let compareZ : (ℂ ⊗[ℚ] VC) ≃ₗ[ℂ] HC :=
    (eulerBettiComparison cn.1).trans (complexBettiToTauCeti TC)
  have hisoZ : isoZ = 𝟙 TZ := (masterCenterNormalData_inducedTopCat_id X I r hr codimension).1
  have hpullZ : ∀ v : VC, pullZ v = v := by
    intro v
    refine DirectSum.induction_on v ?_ ?_ ?_
    · simp only [map_zero]; rfl
    · intro d x
      change DirectSum.lmap (fun k => cohomologyMap ℚ k isoZ)
        (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) d x) =
        DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) d x
      rw [DirectSum.lmap_lof, hisoZ]
      exact congrArg (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) d)
        (LinearMap.congr_fun (AlgebraicTopology.Singular.cohomologyMap_id ℚ TZ d) x)
    · intro v₁ v₂ h₁ h₂
      simp only [map_add, h₁, h₂]; rfl
  have hcompare_one : ∀ a : VC,
      compareZ ((1 : ℂ) ⊗ₜ[ℚ] a) =
        DirectSum.map (rationalToComplexCohomology TC)
          (DirectSum.map (fun m => (rationalCohomologyTauCetiEquiv TC m).toAddMonoidHom) a) :=
    compareZ_one_tmul cn.1
  -- Cup product compatibility of `compareZ`.
  let cupDeg (p q : ℕ) :
      Cohomology ℚ TC p →ₗ[ℚ] Cohomology ℚ TC q →ₗ[ℚ] Cohomology ℚ TC (p + q) :=
    { toFun := fun a =>
        { toFun := fun b => rationalCohomologyCupOnHC TC p q a b
          map_add' := fun b₁ b₂ => (rationalCohomologyTauCetiEquiv TC (p + q)).injective <| by
            simp [rationalCohomologyTauCetiEquiv_cup]
          map_smul' := fun c b => (rationalCohomologyTauCetiEquiv TC (p + q)).injective <| by
            simp [rationalCohomologyTauCetiEquiv_cup] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b =>
        (rationalCohomologyTauCetiEquiv TC (p + q)).injective <| by
          simp [rationalCohomologyTauCetiEquiv_cup]
      map_smul' := fun c a => LinearMap.ext fun b =>
        (rationalCohomologyTauCetiEquiv TC (p + q)).injective <| by
          simp [rationalCohomologyTauCetiEquiv_cup] }
  let cupZ : LinearMap.BilinMap ℚ VC VC :=
    DirectSum.toModule ℚ ℕ (VC →ₗ[ℚ] VC) fun p =>
      LinearMap.flip (DirectSum.toModule ℚ ℕ (Cohomology ℚ TC p →ₗ[ℚ] VC) fun q =>
        LinearMap.flip ((cupDeg p q).compr₂
          (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) (p + q))))
  let cupC := LinearMap.BilinMap.baseChange ℂ cupZ
  have hcompare_mul : ∀ x y : ℂ ⊗[ℚ] VC, compareZ (cupC x y) = compareZ x * compareZ y := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, LinearMap.add_apply, add_mul, hx₁, hx₂]
    | tmul c₁ a =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, mul_add, hy₁, hy₂]
      | tmul c₂ b =>
        have h1 : c₁ ⊗ₜ[ℚ] a = c₁ • ((1 : ℂ) ⊗ₜ[ℚ] a) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h2 : c₂ ⊗ₜ[ℚ] b = c₂ • ((1 : ℂ) ⊗ₜ[ℚ] b) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, h2]
        simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]
        congr 2
        have hcupC_one : cupC ((1 : ℂ) ⊗ₜ[ℚ] a) ((1 : ℂ) ⊗ₜ[ℚ] b) =
            (1 : ℂ) ⊗ₜ[ℚ] (cupZ a b) := by
          simp [cupC, LinearMap.BilinMap.baseChange_tmul]
        rw [hcupC_one, hcompare_one, hcompare_one, hcompare_one,
          ← rationalToComplexMap_mul (ComplexPoint cn.1.over)]
        congr 1
        refine DirectSum.induction_on a ?_ ?_ ?_
        · simp only [map_zero, LinearMap.zero_apply, zero_mul]
        · intro p α
          refine DirectSum.induction_on b ?_ ?_ ?_
          · simp only [map_zero, mul_zero]
          · intro q β
            rw [← DirectSum.lof_eq_of ℚ, ← DirectSum.lof_eq_of ℚ]
            have hcup_lof : cupZ (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) p α)
                (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) q β) =
                DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) (p + q)
                  (rationalCohomologyCupOnHC TC p q α β) := by
              dsimp only [cupZ]
              rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof,
                LinearMap.flip_apply]
              rfl
            rw [hcup_lof, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
              DirectSum.map_of, DirectSum.map_of, DirectSum.map_of]
            change DirectSum.of (fun k => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k))
              (p + q) (rationalCohomologyTauCetiEquiv TC (p + q)
                (rationalCohomologyCupOnHC TC p q α β)) =
              DirectSum.of (fun k => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k))
                p (rationalCohomologyTauCetiEquiv TC p α) *
                DirectSum.of (fun k => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k))
                  q (rationalCohomologyTauCetiEquiv TC q β)
            rw [rationalCohomologyTauCetiEquiv_cup,
              (singularCohomologyCupAlgebra TC ℚ).1 p q _ _]
          · intro b₁ b₂ hb₁ hb₂
            simp only [map_add, mul_add, hb₁, hb₂]
        · intro a₁ a₂ ha₁ ha₂
          simp only [map_add, LinearMap.add_apply, add_mul, ha₁, ha₂]
  -- Unit compatibility of `compareZ`.
  let u0 : Cohomology ℚ TC 0 :=
    (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
      (bettiHcCochainIso ℚ TC).symm).toLinearEquiv.symm
      (TopCat.singularCohomologyZeroOne (k := ℚ) TC))
  let unit : VC := DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) 0 u0
  have hcompare_one_unit : compareZ ((1 : ℂ) ⊗ₜ[ℚ] unit) = 1 := by
    rw [hcompare_one]
    have hQ : DirectSum.map (fun m => (rationalCohomologyTauCetiEquiv TC m).toAddMonoidHom) unit =
        (1 : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℚ) := by
      change DirectSum.map _ (DirectSum.of (fun k => Cohomology ℚ TC k) 0 u0) = _
      rw [DirectSum.map_of]
      have hu0 : rationalCohomologyTauCetiEquiv TC 0 u0 =
          TopCat.singularCohomologyZeroOne (k := ℚ) TC := by
        have hc := cochainModelComparison_eq_homologyMapIso ℚ TC 0
        change (cochainModelComparison ℚ TC 0).toLinearEquiv u0 = _
        rw [hc]
        exact LinearEquiv.apply_symm_apply _ _
      change DirectSum.of (fun k => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k))
        0 (rationalCohomologyTauCetiEquiv TC 0 u0) = _
      rw [hu0]
      exact ((DirectSum.one_def
        (fun n => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n))).trans
        (congrArg _ (singularCohomology_gOne_eq _ ℚ))).symm
    rw [hQ]
    exact rationalToComplexMap_one (ComplexPoint cn.1.over)
  -- Upgrade `compareZ ∘ gZ ∘ compareZ⁻¹` to a ℂ-algebra equivalence `σ : HC ≃ₐ[ℂ] HC`.
  let gZC : (ℂ ⊗[ℚ] VC) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VC) := gZ
  let σ_lin : HC ≃ₗ[ℂ] HC := compareZ.symm.trans (gZC.trans compareZ)
  have hunit_fix : gZC ((1 : ℂ) ⊗ₜ[ℚ] unit) = (1 : ℂ) ⊗ₜ[ℚ] unit := hPresZ.2.2.2.1.2
  have hcup_pres : ∀ a b : ℂ ⊗[ℚ] VC, gZC (cupC a b) = cupC (gZC a) (gZC b) := hPresZ.2.1
  have hσ_one : σ_lin 1 = 1 := by
    have h1 : compareZ.symm 1 = (1 : ℂ) ⊗ₜ[ℚ] unit := by
      rw [← hcompare_one_unit, LinearEquiv.symm_apply_apply]
    change compareZ (gZC (compareZ.symm 1)) = 1
    rw [h1, hunit_fix, hcompare_one_unit]
  have hσ_mul : ∀ x y : HC, σ_lin (x * y) = σ_lin x * σ_lin y := fun x y => by
    change compareZ (gZC (compareZ.symm (x * y))) =
      compareZ (gZC (compareZ.symm x)) * compareZ (gZC (compareZ.symm y))
    have hxy : compareZ.symm (x * y) = cupC (compareZ.symm x) (compareZ.symm y) := by
      apply compareZ.injective
      rw [LinearEquiv.apply_symm_apply, hcompare_mul,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [hxy, hcup_pres, hcompare_mul]
  let σ : HC ≃ₐ[ℂ] HC :=
    { toFun := σ_lin
      invFun := σ_lin.symm
      left_inv := σ_lin.left_inv
      right_inv := σ_lin.right_inv
      map_mul' := hσ_mul
      map_add' := σ_lin.map_add
      map_smul' := σ_lin.map_smul }
  refine ⟨σ, ?_, ?_⟩
  · -- Intertwining with `embedZ l`.
    intro l v
    have hdl := LinearMap.congr_fun (hDecZ l) (compareZ.symm v)
    have hdecZ_eq : decZ l = dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l :=
      LinearMap.ext fun w => by
        dsimp only [decZ, LinearMap.comp_apply]
        rw [hpullZ w]
        rfl
    change hodgeGroupComplexPointActionHom VB HB pt
        ((decZ l).baseChange ℂ (compareZ.symm v)) =
      (decZ l).baseChange ℂ (compareZ.symm (compareZ (gZC (compareZ.symm v))))
    rw [LinearEquiv.symm_apply_apply, hdecZ_eq]
    exact hdl
  · -- Chern classes fixed by `σ`.
    intro i
    let a : ℕ := i.val + 1
    have ha : a ≤ r := i.isLt
    let : AlgebraicGeometry.IsIntegral YZ.left := ‹AlgebraicGeometry.IsIntegral I.subscheme›
    let : ∀ U : TopologicalSpace.Opens (ComplexPoint YZ), ParacompactSpace U :=
      fun U => AlgebraicGeometry.ComplexPoint.openParacompactSpace YZ U
    let : SmoothOfRelativeDimension cn.2.2.1 YZ.hom := cn.2.2.2.1
    let : T2Space (ComplexPoint YZ) := cn.2.2.2.2.2.2.2.2.1
    let : SecondCountableTopology (ComplexPoint YZ) := cn.2.2.2.2.2.2.2.2.2.1
    have hpiece := algebraicBundleChernPiece YZ cn.2.2.1 cn.2.2.2.2.2.2.1 a ha
    let cochainComparison := Classical.choose (betti_hc_cochain_comparison ℚ)
    let κTZ := (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * a)).mapIso
      (cochainComparison TC)
    let idx : Fin (Module.finrank ℂ (Fin r → ℂ) + 1) :=
      i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)
    let q : TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * a) :=
      DirectSum.component ℚ ℕ
        (fun d => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d)) (2 * a)
        (algebraicBundleChernClass YZ r cn.2.2.2.2.2.2.1 ℚ idx)
    let xa : Cohomology ℚ TC (2 * a) := κTZ.hom.hom q
    have hmemFix : (1 : ℂ) ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ (fun d => Cohomology ℚ TC d) (2 * a) xa ∈
        Offline.hodgeGroupComplexFixedSubspace VZ HZ :=
      (hPresZ.2.2.2.2.1 _).mpr (Submodule.mem_iSup_of_mem (a : ℤ) hpiece)
    have hfix_xa : gZC ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ (fun d => Cohomology ℚ TC d) (2 * a) xa) =
        (1 : ℂ) ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ (fun d => Cohomology ℚ TC d) (2 * a) xa :=
      hPresZ.2.2.2.2.2 _ hmemFix
    have hcomp_xa : compareZ ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ (fun d => Cohomology ℚ TC d) (2 * a) xa) =
        algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ idx := by
      rw [hcompare_one]
      change DirectSum.map (rationalToComplexCohomology TC)
        (DirectSum.map (fun m => (rationalCohomologyTauCetiEquiv TC m).toAddMonoidHom)
          (DirectSum.of (fun d => Cohomology ℚ TC d) (2 * a) xa)) = _
      rw [DirectSum.map_of]
      have hhc : cochainComparison TC = bettiHcCochainIso ℚ TC := by
        apply Iso.ext
        ext j φ
        exact (Classical.choose_spec (betti_hc_cochain_comparison ℚ)).1 TC j φ
      have htau_xa : rationalCohomologyTauCetiEquiv TC (2 * a) xa = q := by
        change (cochainModelComparison ℚ TC (2 * a)).toLinearEquiv (κTZ.hom.hom q) = q
        rw [cochainModelComparison_eq_homologyMapIso ℚ TC (2 * a)]
        change (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * a)).mapIso
            (bettiHcCochainIso ℚ TC).symm).hom.hom (κTZ.hom.hom q)) = q
        dsimp only [κTZ]
        rw [hhc]
        have hcomp_id :=
          ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * a)).mapIso
            (bettiHcCochainIso ℚ TC)).hom_inv_id
        have hcomp_app :
            (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * a)).mapIso
              (bettiHcCochainIso ℚ TC)).hom ≫
            ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * a)).mapIso
              (bettiHcCochainIso ℚ TC)).inv).hom q = q := by
          rw [hcomp_id]; rfl
        exact hcomp_app
      have hof_q : DirectSum.of (fun d => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d))
          (2 * a) (rationalCohomologyTauCetiEquiv TC (2 * a) xa) =
          algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℚ idx := by
        rw [htau_xa]
        let atl := (exists_topologicalVectorBundleOnPointsAtlas cn.1.over r cn.2.2.2.2.2.2.1).some
        have hspec := masterNormalChernClass_spec (ComplexPoint cn.1.over) (Fin r → ℂ)
          (topologicalVectorBundleOnPoints cn.1.over r cn.2.2.2.2.2.2.1 atl).Fiber ℚ
        have heq_cls := algebraicBundleChernClass_eq cn.1.over r cn.2.2.2.2.2.2.1 atl ℚ
        have hhomog : ∀ d : ℕ, d ≠ 2 * a →
            (algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℚ idx) d = 0 := by
          intro d hd
          obtain ⟨α, hα⟩ := hspec.2.1 idx
          rw [heq_cls, hα]
          have hne : d ≠ 2 * idx.val := by
            have hidx : idx.val = a := rfl
            omega
          exact DirectSum.of_eq_of_ne
            (β := fun n => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n))
            (2 * idx.val) d α hne
        ext d
        by_cases hd : d = 2 * a
        · subst hd
          rw [DirectSum.of_eq_same]
          rfl
        · rw [DirectSum.of_eq_of_ne
            (β := fun n => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n))
            (2 * a) d _ hd, hhomog d hd]
      change DirectSum.map (rationalToComplexCohomology TC)
        (DirectSum.of _ (2 * a) (rationalCohomologyTauCetiEquiv TC (2 * a) xa)) = _
      rw [hof_q]
      let atl := (exists_topologicalVectorBundleOnPointsAtlas cn.1.over r cn.2.2.2.2.2.2.1).some
      rw [algebraicBundleChernClass_eq cn.1.over r cn.2.2.2.2.2.2.1 atl ℚ,
        algebraicBundleChernClass_eq cn.1.over r cn.2.2.2.2.2.2.1 atl ℂ]
      exact masterNormalChernClass_rationalToComplex (ComplexPoint cn.1.over) (Fin r → ℂ)
        (topologicalVectorBundleOnPoints cn.1.over r cn.2.2.2.2.2.2.1 atl).Fiber idx
    change compareZ (gZC (compareZ.symm (algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ idx))) = _
    rw [← hcomp_xa, LinearEquiv.symm_apply_apply]
    exact congrArg compareZ hfix_xa

end HodgeAtoms
