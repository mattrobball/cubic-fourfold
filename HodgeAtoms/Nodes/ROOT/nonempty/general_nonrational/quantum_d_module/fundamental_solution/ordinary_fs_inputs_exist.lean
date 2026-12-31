module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.rational_comparison
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective_maximal
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.BilinearForm.Properties

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Extending coefficients from rational to complex singular cohomology preserves the
unit in the total cohomology ring. -/
@[blueprint "HodgeAtoms.rationalToComplexMap_one"]
theorem rationalToComplexMap_one (Z : Type) [TopologicalSpace Z] :
    DirectSum.map (rationalToComplexCohomology (TopCat.of Z)) (1 : OrdinaryCohomologyRing Z ℚ) =
      1 := by
  classical
  have h1ℚ : (1 : OrdinaryCohomologyRing Z ℚ) =
      DirectSum.of _ 0 ((TopCat.of Z).singularCochainComplex
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) |>.homologyπ 0
        ((TopCat.of Z).constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ)))) :=
    (singularCohomologyCupAlgebra (TopCat.of Z) ℚ).2.1
  have h1ℂ : (1 : OrdinaryCohomologyRing Z ℂ) =
      DirectSum.of _ 0 ((TopCat.of Z).singularCochainComplex
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) |>.homologyπ 0
        ((TopCat.of Z).constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ)))) :=
    (singularCohomologyCupAlgebra (TopCat.of Z) ℂ).2.1
  rw [h1ℚ, h1ℂ, DirectSum.map_of]
  congr 1
  rw [← rationalToComplexLinear_apply, rationalToComplexLinear_one]

/-- Extending coefficients from rational to complex singular cohomology preserves the
external cup product along the coordinate projections of a power of `Y`. -/
@[blueprint "HodgeAtoms.externalCupProduct_rationalToComplex"]
theorem externalCupProduct_rationalToComplex (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (α : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) :
    externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n)
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ α) =
      DirectSum.map (rationalToComplexCohomology
          (TopCat.of (ComplexPoint (schemePower Y.over n))))
        (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α) := by
  classical
  have hlistprod : ∀ l : List (OrdinaryCohomologyRing (ComplexPoint (schemePower Y.over n)) ℚ),
      DirectSum.map (rationalToComplexCohomology
          (TopCat.of (ComplexPoint (schemePower Y.over n)))) l.prod =
        (l.map (DirectSum.map (rationalToComplexCohomology
          (TopCat.of (ComplexPoint (schemePower Y.over n)))))).prod := by
    intro l
    induction l with
    | nil => simp [rationalToComplexMap_one]
    | cons a t ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, rationalToComplexMap_mul, ih]
  have hpull : ∀ i : Fin n,
      ordinaryCohomologyPullback ℂ (Stack.schemePowerProjTop Y.over n i).hom
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
            (α i)) =
        DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n))))
          (ordinaryCohomologyPullback ℚ (Stack.schemePowerProjTop Y.over n i).hom (α i)) := by
    intro i
    ext r
    show ((ordinaryCohomologyPullback ℂ (Stack.schemePowerProjTop Y.over n i).hom).toLinearMap
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
            (α i))) r =
        (DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n))))
          ((ordinaryCohomologyPullback ℚ (Stack.schemePowerProjTop Y.over n i).hom).toLinearMap
            (α i))) r
    rw [ordinaryCohomologyPullback_toLinearMap, ordinaryCohomologyPullback_toLinearMap]
    simp only [DirectSum.lmap_apply, DirectSum.map_apply]
    exact rationalToComplexCohomology_naturality (Stack.schemePowerProjTop Y.over n i) r
      ((α i) r)
  rw [externalCupProduct_eq_def, externalCupProduct_eq_def]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  rw [hlistprod]
  congr 1
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
  apply List.map_congr_left
  intro i _
  exact hpull i

/-- The fixed-class complex descendant value: the degree `2k` component of the external
cup product of the insertions, paired over `ℂ` with the descendant cycle class, when the
cycle dimension is nonnegative, and zero otherwise. -/
@[blueprint "HodgeAtoms.complexDescendantFixed"]
noncomputable def complexDescendantFixed (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (α : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) : ℂ :=
  if h : 0 ≤ descendantCycleDim Y n b β then
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower Y.over n)))
      (2 * (descendantCycleDim Y n b β).toNat)
      (DirectSum.component ℂ ℕ
        (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
        (2 * (descendantCycleDim Y n b β).toNat)
        (externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n) α))
      (descendantCycleClass Y n b β (descendantCycleDim Y n b β).toNat
        (Int.toNat_of_nonneg h).symm)
  else 0

/-- On rational insertions extended to complex coefficients, the complex fixed-class
descendant value is the rational descendant integral viewed in `ℂ`. -/
@[blueprint "HodgeAtoms.complexDescendantFixed_cast"]
theorem complexDescendantFixed_cast (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (α : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) :
    ((descendantCorrelators Y n b).1 β α : ℂ) =
      complexDescendantFixed Y n b β
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ α) := by
  by_cases hnn : 0 ≤ descendantCycleDim Y n b β
  · obtain ⟨k, hk0⟩ := Int.eq_ofNat_of_zero_le hnn
    have hk : descendantCycleDim Y n b β = Int.ofNat k := hk0
    have htoNat : (descendantCycleDim Y n b β).toNat = k := by rw [hk]; rfl
    calc ((descendantCorrelators Y n b).1 β α : ℂ)
        = ((mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * k)
            (DirectSum.component ℚ ℕ
              (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
                (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * k)
              (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α))
            (descendantCycleClass Y n b β k hk) : ℚ) : ℂ) := by
          rw [descendantCorrelators_one_apply_ofNat Y n b β α k hk]
      _ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * k)
            (rationalToComplexCohomology
              (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * k)
              (DirectSum.component ℚ ℕ
                (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
                  (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * k)
                (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α)))
            (descendantCycleClass Y n b β k hk) :=
          (liebermanRationalStructurePairingCompatibility _ _ _ _).symm
      _ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * k)
            (DirectSum.component ℂ ℕ
              (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * k)
              (DirectSum.map (rationalToComplexCohomology
                  (TopCat.of (ComplexPoint (schemePower Y.over n))))
                (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α)))
            (descendantCycleClass Y n b β k hk) := by
          congr 1
      _ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * k)
            (DirectSum.component ℂ ℕ
              (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * k)
              (externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n)
                (DirectSum.map (rationalToComplexCohomology
                  (TopCat.of (ComplexPoint Y.over))) ∘ α)))
            (descendantCycleClass Y n b β k hk) := by
          rw [externalCupProduct_rationalToComplex]
      _ = complexDescendantFixed Y n b β
            (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ α) := by
          unfold complexDescendantFixed
          rw [dif_pos hnn]
          subst htoNat
          rfl
  · rw [descendantCorrelators_one_apply_neg Y n b β α (lt_of_not_ge hnn)]
    unfold complexDescendantFixed
    rw [dif_neg hnn]
    exact Rat.cast_zero

/-- The complex fixed-class descendant value is complex-multilinear in the insertions. -/
@[blueprint "HodgeAtoms.complexDescendantFixed_multilinear"]
theorem complexDescendantFixed_multilinear (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    ∃ F : MultilinearMap (RingHom.id ℂ)
        (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ,
      ∀ α : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
        F α = complexDescendantFixed Y n b β α := by
  by_cases hnn : 0 ≤ descendantCycleDim Y n b β
  · refine ⟨⟨fun α => complexDescendantFixed Y n b β α, ?_, ?_⟩, fun α => rfl⟩
    · intro _ α i x y
      unfold complexDescendantFixed
      simp only [dif_pos hnn, MultilinearMap.map_update_add, map_add, LinearMap.add_apply]
    · intro _ α i c x
      unfold complexDescendantFixed
      simp only [dif_pos hnn, MultilinearMap.map_update_smul, map_smul, LinearMap.smul_apply,
        RingHom.id_apply]
  · refine ⟨0, fun α => ?_⟩
    unfold complexDescendantFixed
    rw [dif_neg hnn]
    simp

/-- The Poincaré pairing form on complex total cohomology, transported from the canonical
pairing along the Betti comparison equivalence. -/
@[blueprint "HodgeAtoms.ordinaryFSPairingForm"]
noncomputable def ordinaryFSPairingForm (Y : SmoothProjectiveComplexVariety) :
    LinearMap.BilinForm ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
  (canonicalPoincarePairing Y).1.compl₁₂
    (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm.toLinearMap
    (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm.toLinearMap

/-- The transported Poincaré pairing form is nondegenerate. -/
@[blueprint "HodgeAtoms.ordinaryFSPairingForm_nondegenerate"]
theorem ordinaryFSPairingForm_nondegenerate (Y : SmoothProjectiveComplexVariety) :
    (ordinaryFSPairingForm Y).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · simp only [ordinaryFSPairingForm, LinearMap.compl₁₂_apply] at hx
    have h0 : (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm x = 0 :=
      (canonicalPoincarePairing Y).2.1 _ (fun z => by
        simpa using hx ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))) z))
    have h4 := congrArg (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))) h0
    simpa using h4
  · simp only [ordinaryFSPairingForm, LinearMap.compl₁₂_apply] at hy
    have h0 : (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm y = 0 :=
      (canonicalPoincarePairing Y).2.2 _ (fun z => by
        simpa using hy ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))) z))
    have h4 := congrArg (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))) h0
    simpa using h4

/-- The perfect Poincaré pairing on complex total cohomology, as a linear equivalence
to the dual. -/
@[blueprint "HodgeAtoms.ordinaryFSPairingEquiv"]
noncomputable def ordinaryFSPairingEquiv (Y : SmoothProjectiveComplexVariety) :
    OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := by
  haveI : FiniteDimensional ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := by
    obtain ⟨M, b, _, _⟩ := exists_homogeneousBasis_ordinaryCohomologyRing Y
    exact Module.Finite.of_basis b
  exact (ordinaryFSPairingForm Y).toDual (ordinaryFSPairingForm_nondegenerate Y)

/-- Evaluating the perfect pairing is evaluating the pairing form. -/
@[blueprint "HodgeAtoms.ordinaryFSPairingEquiv_apply"]
theorem ordinaryFSPairingEquiv_apply (Y : SmoothProjectiveComplexVariety)
    (x y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    ordinaryFSPairingEquiv Y x y = ordinaryFSPairingForm Y x y := by
  haveI : FiniteDimensional ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := by
    obtain ⟨M, b, _, _⟩ := exists_homogeneousBasis_ordinaryCohomologyRing Y
    exact Module.Finite.of_basis b
  exact LinearMap.BilinForm.toDual_def _

/-- On rational classes, the transported Poincaré pairing agrees with the degree-zero
three-point descendant invariant including the unit. -/
@[blueprint "HodgeAtoms.ordinaryFSPairingValue"]
theorem ordinaryFSPairingValue (Y : SmoothProjectiveComplexVariety)
    (x y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) :
    ordinaryFSPairingEquiv Y
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) x)
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) y) =
      ((descendantCorrelators Y 3 (fun _ => 0)).2 0 ![x, y, 1] : ℂ) := by
  classical
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  have hcmp : ∀ (w : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (r : ℕ),
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) r).hom
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm w r) = w r := by
    intro w r
    have hfwd : ∀ (u : DirectSum ℕ (fun r => AlgebraicTopology.Singular.Cohomology ℂ
        (TopCat.of (ComplexPoint Y.over)) r)) (r : ℕ),
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))) u) r =
          (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) r).symm (u r) := by
      intro u r
      simp [complexBettiToTauCeti.eq_def, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply]
    have h2 := hfwd ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm w) r
    rw [LinearEquiv.apply_symm_apply] at h2
    have h3 : (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm w r =
        complexBettiCompare (TopCat.of (ComplexPoint Y.over)) r (w r) :=
      (LinearEquiv.symm_apply_eq _).mp h2.symm
    rw [h3]
    simp [complexBettiCompare.eq_def]
  rw [ordinaryFSPairingEquiv_apply]
  have hform : ordinaryFSPairingForm Y
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) x)
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) y) =
      (canonicalPoincarePairing Y).1
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) x))
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) y)) := by
    simp [ordinaryFSPairingForm]
  rw [hform]
  have hcan := canonicalPoincarePairing_apply Y
    ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm
      (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) x))
    ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm
      (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) y))
  dsimp only at hcan
  rw [hcan]
  simp only [LinearEquiv.apply_symm_apply]
  rw [← rationalToComplexMap_mul]
  rw [integration_eq_mixedKroneckerPairing]
  rw [hcmp]
  rw [descendantNumericalCorrelator_zero]
  rw [descendantCorrelators_one_cast_eq_primaryCorrelator]
  have hvec : (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘
        ![x, y, 1]) =
      ![DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) x,
        DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) y, 1] := by
    funext i
    fin_cases i <;> simp [rationalToComplexMap_one]
  rw [hvec]
  have hdeg := degreeZero_threePoint_correlator Y (TopologicalSpace.dim Y.over.left)
    ![DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) x,
      DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) y, 1]
  dsimp only at hdeg
  rw [hdeg, externalCupProduct_id_three, mul_one, ← rationalToComplexMap_mul,
    rationalFundamentalClass_eq_analytic_orientation]
  rfl

/-- Existence of ordinary fundamental-solution inputs: a perfect Poincaré pairing and
complex-multilinear last-mark correlators matching the numerical descendant integrals. -/
@[blueprint "ordinary_fs_inputs_exist"]
theorem ordinaryFSInputsExist (Y : SmoothProjectiveComplexVariety) :
    let HY := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let DY := effectiveNumericalCurveClasses Y.structureMap
    ∃ (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
      (corY : DY → ℕ → List HY → Module.Dual ℂ HY),
      OrdinaryFundamentalSolutionInputs Y BY corY := by
  classical
  set ins : (l : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ → Fin (l.length + 1) →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    fun l b i => (l ++ [b]).get (Fin.cast (by simp) i) with hins
  have ins_castSucc : ∀ (l : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (b : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (j : Fin l.length),
      ins l b (Fin.castSucc j) = l.get j := by
    intro l b j
    simp [hins]
  have ins_last : ∀ (l : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (b : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      ins l b (Fin.last l.length) = b := by
    intro l b
    simp [hins]
  have ins_update_self : ∀ (l : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (b : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      Function.update (ins l b) (Fin.last l.length) b = ins l b := by
    intro l b
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [ins_castSucc, ins_last]
  have ins_update_other : ∀ (l : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (b₁ b₂ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      Function.update (ins l b₁) (Fin.last l.length) b₂ = ins l b₂ := by
    intro l b₁ b₂
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [ins_castSucc, ins_last]
  have ins_add : ∀ (l : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (b₁ b₂ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      ins l (b₁ + b₂) = Function.update (ins l b₁) (Fin.last l.length) (b₁ + b₂) := by
    intro l b₁ b₂
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [ins_castSucc, ins_last]
  have ins_smul : ∀ (l : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (c : ℂ)
      (b : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      ins l (c • b) = Function.update (ins l b) (Fin.last l.length) (c • b) := by
    intro l c b
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [ins_castSucc, ins_last]
  have hterm : ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
      {m₁ m₂ : ℕ} (h : m₁ = m₂) {p₁ : Fin m₁ → ℕ} {p₂ : Fin m₂ → ℕ}
      (hp : ∀ i : Fin m₂, p₁ (Fin.cast h.symm i) = p₂ i)
      {α₁ : Fin m₁ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
      {α₂ : Fin m₂ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
      (hα : ∀ i : Fin m₂, α₁ (Fin.cast h.symm i) = α₂ i),
      complexDescendantFixed Y m₁ p₁ β α₁ = complexDescendantFixed Y m₂ p₂ β α₂ := by
    intro β m₁ m₂ h p₁ p₂ hp α₁ α₂ hα
    subst h
    congr 1
    · funext i; exact hp i
    · funext i; exact hα i
  refine ⟨ordinaryFSPairingEquiv Y, fun d k xs =>
    ⟨⟨fun b => ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
        complexDescendantFixed Y (xs.length + 1)
          (fun i => if i.val = xs.length then k else 0) β (ins xs b), by
      intro b₁ b₂
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro β _
      calc complexDescendantFixed Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β (ins xs (b₁ + b₂))
          = Classical.choose (complexDescendantFixed_multilinear Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β) (ins xs (b₁ + b₂)) :=
            (Classical.choose_spec (complexDescendantFixed_multilinear Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β) _).symm
        _ = Classical.choose (complexDescendantFixed_multilinear Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β)
              (Function.update (ins xs b₁) (Fin.last xs.length) (b₁ + b₂)) :=
            congrArg _ (ins_add xs b₁ b₂)
        _ = Classical.choose (complexDescendantFixed_multilinear Y (xs.length + 1)
                (fun i => if i.val = xs.length then k else 0) β)
                (Function.update (ins xs b₁) (Fin.last xs.length) b₁) +
              Classical.choose (complexDescendantFixed_multilinear Y (xs.length + 1)
                (fun i => if i.val = xs.length then k else 0) β)
                (Function.update (ins xs b₁) (Fin.last xs.length) b₂) :=
            (Classical.choose (complexDescendantFixed_multilinear Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β)).map_update_add _ _ _ _
        _ = complexDescendantFixed Y (xs.length + 1)
                (fun i => if i.val = xs.length then k else 0) β (ins xs b₁) +
              complexDescendantFixed Y (xs.length + 1)
                (fun i => if i.val = xs.length then k else 0) β (ins xs b₂) := by
            simp only [Classical.choose_spec (complexDescendantFixed_multilinear Y
              (xs.length + 1) (fun i => if i.val = xs.length then k else 0) β),
              ins_update_self, ins_update_other]⟩, by
      intro c b
      dsimp only
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro β _
      calc complexDescendantFixed Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β (ins xs (c • b))
          = Classical.choose (complexDescendantFixed_multilinear Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β) (ins xs (c • b)) :=
            (Classical.choose_spec (complexDescendantFixed_multilinear Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β) _).symm
        _ = Classical.choose (complexDescendantFixed_multilinear Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β)
              (Function.update (ins xs b) (Fin.last xs.length) (c • b)) :=
            congrArg _ (ins_smul xs c b)
        _ = (RingHom.id ℂ) c • Classical.choose (complexDescendantFixed_multilinear Y
                (xs.length + 1) (fun i => if i.val = xs.length then k else 0) β)
                (Function.update (ins xs b) (Fin.last xs.length) b) :=
            (Classical.choose (complexDescendantFixed_multilinear Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β)).map_update_smul _ _ _ _
        _ = c • complexDescendantFixed Y (xs.length + 1)
              (fun i => if i.val = xs.length then k else 0) β (ins xs b) := by
            simp only [Classical.choose_spec (complexDescendantFixed_multilinear Y
              (xs.length + 1) (fun i => if i.val = xs.length then k else 0) β),
              ins_update_self, RingHom.id_apply]⟩, ?_⟩
  rw [OrdinaryFundamentalSolutionInputs.eq_def]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact ordinaryFSPairingValue Y x y
  · intro d k n
    have hspec : ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint Y.over))
        (α : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        Classical.choose (complexDescendantFixed_multilinear Y (n + 1)
          (fun i => if i.val = n then k else 0) β) α =
          complexDescendantFixed Y (n + 1) (fun i => if i.val = n then k else 0) β α :=
      fun β α => Classical.choose_spec (complexDescendantFixed_multilinear Y (n + 1) (fun i => if i.val = n then k else 0) β) α
    refine ⟨∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
      (Classical.choose (complexDescendantFixed_multilinear Y (n + 1)
        (fun i => if i.val = n then k else 0) β)).curryRight, fun xs => ?_⟩
    apply LinearMap.ext
    intro b
    simp only [MultilinearMap.sum_apply, LinearMap.sum_apply, MultilinearMap.curryRight_apply,
      hspec]
    apply Finset.sum_congr rfl
    intro β _
    apply hterm β (h := by simp) ?_ ?_
    · intro i
      simp [List.length_ofFn]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [ins_castSucc, ins_last, Fin.snoc_castSucc, Fin.snoc_last, List.get_ofFn]
      · intro j
        have e1 : Fin.cast (show (List.ofFn xs).length + 1 = n + 1 by simp) (Fin.castSucc j) =
            Fin.castSucc (Fin.cast (show (List.ofFn xs).length = n by simp) j) := by
          apply Fin.ext
          simp
        calc (Fin.snoc xs b : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
                (Fin.cast (show (List.ofFn xs).length + 1 = n + 1 by simp) (Fin.castSucc j))
            = (Fin.snoc xs b : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
                (Fin.castSucc (Fin.cast (show (List.ofFn xs).length = n by simp) j)) :=
              congrArg (Fin.snoc xs b : Fin (n + 1) →
                OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) e1
          _ = xs (Fin.cast (show (List.ofFn xs).length = n by simp) j) := by
              rw [Fin.snoc_castSucc]
          _ = (List.ofFn xs).get j := by rw [List.get_ofFn]
          _ = ins (List.ofFn xs) b (Fin.castSucc j) := (ins_castSucc _ _ _).symm
  · intro d k xs b
    rw [descendantNumericalCorrelator_eq_sum]
    simp only [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [complexDescendantFixed_cast]
    apply hterm β (h := by simp) ?_ ?_
    · intro i
      simp [List.length_map]
    · intro i
      have hcast : ∀ j : Fin (xs.length + 1),
          ins (xs.map (DirectSum.map (rationalToComplexCohomology
              (TopCat.of (ComplexPoint Y.over)))))
              (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) b)
              (Fin.cast (by simp) j) =
            (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘
              (xs ++ [b]).get) (Fin.cast (by simp) j) := by
        intro j
        refine Fin.lastCases ?_ ?_ j <;> simp [hins, ins_castSucc, ins_last]
      exact hcast (Fin.cast (by simp) i)

end HodgeAtoms
