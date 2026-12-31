module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_ordinary_potential.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_dual_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.degree_two_letters
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped DirectSum

namespace HodgeAtoms

open scoped Classical in
/-- A dual basis and a descendant potential which meet the defining equations are the dual
coordinates and the potential used in the ordinary genus-zero cone. -/
theorem ordinaryConeData_unique (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A) {L : ℕ}
    (φ : Module.Basis (Fin L) ℂ (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j))
    (degree : Fin L → ℕ) (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
    (hcls : ∀ i, φ i =
      DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
    (G : ∀ n : ℕ, (Fin n → ℕ) → effectiveNumericalCurveClasses Y.structureMap →
      _root_.MultilinearMap (RingHom.id ℂ)
        (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ)
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) →
      ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA))
    (dual : (Fin L → ℂ) ≃ₗ[ℂ] (Fin L → ℂ))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hG : ∀ n p d (x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ),
      G n p d (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
        ((descendantCorrelators Y n p).2 d x : ℚ))
    (hF : ∀ m d, (F m).val.coeff d =
      descendantBulkCoefficient (fun j : ℕ ×ₗ Fin L => decide (degree j.2 % 2 = 1)) m
        (fun xs => if d = 0 ∧ xs.length < 3 then 0 else
          (-1 : ℂ) ^ (xs.map Prod.fst).sum *
            G xs.length (fun i => (xs.get i).1) d (fun i => φ (xs.get i).2)))
    (hin : OrdinaryFundamentalSolutionInputs Y B cor)
    (hdual : ∀ a b, (∑ c, B (φ b) (φ c) * dual (Pi.single a 1) c) = if b = a then 1 else 0) :
    (∀ a b, dual (Pi.single a 1) b =
      ordinaryDualCoordinates (ordinaryPoincarePairing Y)
        (ordinaryPoincarePairing_nondegenerate Y) φ a b) ∧
    ∀ m, F m = complexOrdinaryNovikovPotential Y (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
      (fun j => (ofLex j).1) (fun j => decide (degree (ofLex j).2 % 2 = 1))
      (TopologicalSpace.dim Y.over.left) A hA (fun j => degree (ofLex j).2)
      (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m := by
  letI : FiniteDimensional ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.Finite.of_basis φ
  have step1 : ∀ n p d, G n p d = complexDescendantCorrelator Y n p d := by
    intro n p d
    exact (existsUnique_complexDescendantCorrelator Y n p d).unique (hG n p d)
      (complexDescendantCorrelator_rational Y n p d)
  let T := TopCat.of (ComplexPoint Y.over)
  let Hq := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  let change : Hq →+ OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    DirectSum.map (rationalToComplexCohomology T)
  have hPoincare : ∀ x y : Hq, ordinaryPoincarePairing Y (change x) (change y) =
      ((descendantCorrelators Y 3 (fun _ => 0)).2 0 ![x, y, 1] : ℚ) := by
    intro x y
    rw [ordinaryPoincarePairing_eq_tauCeti, QRR.tauCetiPoincarePairing_eq_canonical]
    have h1 : change (1 : Hq) = (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := by
      dsimp only [change]
      rw [DirectSum.one_def, singularCohomology_gOne_eq, DirectSum.one_def,
        singularCohomology_gOne_eq, DirectSum.map_of, ChernPairing.changeQC_zeroOne]
    have ht : change ∘ ![x, y, (1 : Hq)] = ![change x, change y,
        (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact h1
    have hc := complexDescendantCorrelator_rational Y 3 (fun _ => 0) 0 ![x, y, 1]
    rw [complexDescendantCorrelator_zero_eq_numericalPrimaryCorrelator, ht,
      (degree_zero_primary_correlators Y (TopologicalSpace.dim Y.over.left)).1, mul_one] at hc
    rw [canonicalPoincarePairing_apply, ← hc]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hBP : OrdinaryFundamentalSolutionInputs Y
      ((ordinaryPoincarePairing Y).toDual (ordinaryPoincarePairing_nondegenerate Y)) cor :=
    ⟨fun x y => by
      rw [LinearMap.BilinForm.toDual_def]
      exact hPoincare x y, hin.2⟩
  have hBB : B = (ordinaryPoincarePairing Y).toDual
      (ordinaryPoincarePairing_nondegenerate Y) :=
    (ordinaryFundamentalSolutionInputs_unique Y B _ cor cor hin hBP).1
  have hBbilin : ∀ u v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
      (B u) v = ordinaryPoincarePairing Y u v := fun u v => by
    rw [hBB]
    exact LinearMap.BilinForm.toDual_def _
  constructor
  · intro a b
    rw [ordinaryDualCoordinates_def]
    have hvD2 : ∀ bb, ordinaryPoincarePairing Y (φ bb)
        (LinearMap.BilinForm.dualBasis (LinearMap.flip (ordinaryPoincarePairing Y))
          (ordinaryPoincarePairing_nondegenerate Y).flip φ a) = if bb = a then 1 else 0 := by
      intro bb
      have h := LinearMap.BilinForm.apply_dualBasis_left
        (ordinaryPoincarePairing_nondegenerate Y).flip φ a bb
      rwa [LinearMap.BilinForm.flip_apply] at h
    have hvsum : ∀ bb, ordinaryPoincarePairing Y (φ bb)
        (∑ c, dual (Pi.single a 1) c • φ c) = if bb = a then 1 else 0 := by
      intro bb
      have hsum : ∀ u, ordinaryPoincarePairing Y u (∑ c, dual (Pi.single a 1) c • φ c)
          = ∑ c, dual (Pi.single a 1) c * ordinaryPoincarePairing Y u (φ c) := by
        intro u
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, smul_eq_mul]
      rw [hsum]
      calc ∑ c, dual (Pi.single a 1) c * ordinaryPoincarePairing Y (φ bb) (φ c)
          = ∑ c, B (φ bb) (φ c) * dual (Pi.single a 1) c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hBbilin (φ bb) (φ c)]
            exact mul_comm _ _
        _ = if bb = a then 1 else 0 := hdual a bb
    have hsub : ∀ bb, ordinaryPoincarePairing Y (φ bb)
        ((∑ c, dual (Pi.single a 1) c • φ c) -
          LinearMap.BilinForm.dualBasis (LinearMap.flip (ordinaryPoincarePairing Y))
            (ordinaryPoincarePairing_nondegenerate Y).flip φ a) = 0 := by
      intro bb
      rw [map_sub, hvsum bb, hvD2 bb, sub_self]
    have hHspan : ∀ u : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
        ordinaryPoincarePairing Y u
          ((∑ c, dual (Pi.single a 1) c • φ c) -
            LinearMap.BilinForm.dualBasis (LinearMap.flip (ordinaryPoincarePairing Y))
              (ordinaryPoincarePairing_nondegenerate Y).flip φ a) = 0 := by
      intro u
      have hmem : u ∈ Submodule.span ℂ (Set.range φ) := by
        rw [Module.Basis.span_eq φ]
        exact Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨i, rfl⟩
        exact hsub i
      · simp
      · intro u₁ u₂ _ _ hu₁ hu₂
        rw [map_add, LinearMap.add_apply, hu₁, hu₂, add_zero]
      · intro c u₁ _ hu₁
        rw [map_smul, LinearMap.smul_apply, hu₁, smul_zero]
    have hzero := (ordinaryPoincarePairing_nondegenerate Y).2 _ hHspan
    have hveq := sub_eq_zero.mp hzero
    rw [← hveq]
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply',
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro m
    apply Subtype.ext
    apply TauCeti.NovikovSeries.ext
    intro d
    rw [hF m d, complexOrdinaryNovikovPotential_coeff]
    congr 1
    funext xs
    by_cases hcase : d = 0 ∧ xs.length < 3
    · rw [ite_eq_left hcase, ite_eq_left hcase]
    · rw [ite_eq_right hcase, ite_eq_right hcase, step1 xs.length (fun i => (xs.get i).1) d]
      rfl

end HodgeAtoms
