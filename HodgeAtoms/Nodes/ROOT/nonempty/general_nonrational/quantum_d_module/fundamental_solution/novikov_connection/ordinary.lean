module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import Mathlib.GroupTheory.GroupAction.Embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_finite_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.scalar_extension_matrix_of_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.homogeneous
import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.quantum.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped DirectSum Classical MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

attribute [local irreducible] novikovRing zBulkSeriesRing quantumProduct quantumDModule actualZBulkSeriesRing

/-- The ordinary Novikov equation, with coefficientwise Laurent finiteness
and its constant-column form. -/
theorem ordinaryFundamentalSolutionNovikovQDE :
    ∀ (Y : SmoothProjectiveComplexVariety)
        (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
        (hA : IsAmple Y.scheme A) (L : ℕ)
        (φ : Module.Basis (Fin (L + 1)) ℚ
          (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
        (deg : Fin (L + 1) → ℕ)
        (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
        (hunit : φ 0 = DirectSum.of _ 0
          (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))),
      let N := TopologicalSpace.dim Y.over.left
      letI : SmoothOfRelativeDimension N Y.over.hom :=
        inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
      letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
      letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Y.structureMap)
      letI : SecondCountableTopology (ComplexPoint Y.over) :=
        ComplexPoint.secondCountableTopology Y.over
      let J := Fin (L + 1)
      let TY := TopCat.of (ComplexPoint Y.over)
      let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
      let D := effectiveNumericalCurveClasses Y.structureMap
      let g := novikov_ring.actualNovikovGrading Y.over N
      let dτ : J → ℤ := fun i => 2 - (deg i : ℤ)
      let ε : J → ZMod 2 := fun i => (deg i : ZMod 2)
      let QDM := quantumDModule Y A hA L φ deg hφ hunit
      have hT : QDM.1 = actualZBulkSeriesRing Y A hA L φ deg hφ hunit :=
        (actualZBulkSeriesRing_eq_quantumDModule_fst Y A hA L φ deg hφ hunit).symm
      let V := J → QDM.1
      let star : V →+ V →+ V := QDM.2.1
      let nablaQ := QDM.2.2.2.2.2.2.1
      let ω : AmpleRealDivisorClass Y.scheme :=
        ⟨1, one_pos, fun _ => A, fun _ => hA, fun _ => 1, fun _ => one_pos⟩
      letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal Y.structureMap ω
      let compareQ (n : ℕ) :
          ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) ≃ₗ[ℚ]
            Singular.Cohomology ℚ TY n :=
        (cochainModelComparison ℚ TY n).symm.toLinearEquiv
      let φC (j : J) : H :=
        DirectSum.map (rationalToComplexCohomology TY)
          (DirectSum.congrLinearEquiv (fun n => (compareQ n).symm) (φ j))
      let odd (j : J) : Bool := decide (Odd (deg j))
      let coeffs (f : V) (d : D) (m : J →₀ ℕ) : (J × ℕ) →₀ ℂ :=
        if TauCeti.OddSquarefree ε m then
          ∑ j : J,
            let fj : actualZBulkSeriesRing Y A hA L φ deg hφ hunit := hT ▸ f j
            ∑ w ∈ actualZBulkSeriesRingWeights Y A hA L φ deg hφ hunit fj,
              let diff : ℤ := w - g d - Finsupp.weight dτ m
              if 0 ≤ diff ∧ diff % 2 = 0 then
                let k : ℕ := (diff / 2).toNat
                let evenM : {i : J // Even (deg i)} →₀ ℕ :=
                  Finsupp.ofSupportFinite (fun i => m i.1)
                    (Set.finite_univ.subset (Set.subset_univ _))
                let oddS : Finset {i : J // Odd (deg i)} :=
                  Finset.univ.filter (fun i => m i.1 ≠ 0)
                Finsupp.single (j, k)
                  (actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w
                    ((k, d), (evenM, oddS)) fj)
              else 0
        else 0
      let C₂ := TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
      let lift₂ (ξ : C₂) : V :=
        quantumDModuleDegreeTwoLift Y A hA L φ deg hφ hunit ξ
      let numPair := Classical.choose (numericalPairing Y.over N).2
      ∀ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
        OrdinaryFundamentalSolutionInputs Y B cor →
        let Mapply (f : V) (d : D) (m : J →₀ ℕ) (i : ℤ) : H :=
          fundamentalSolutionTangentCoefficient B φC odd cor φC odd (coeffs f) d m i
        (∀ (f : V) (d : D) (m : J →₀ ℕ),
          (Function.support (fun i : ℤ => Mapply f d m i)).Finite) ∧
        ∀ (ξ : C₂),
          let ξH : H := DirectSum.of _ 2 ξ
          (∀ (f : V) (d : D) (m : J →₀ ℕ) (i : ℤ),
            Mapply (nablaQ ξ f) d m (i + 1) =
              numPair ξ d.1 • Mapply f d m i + ξH * Mapply f d m (i + 1)) ∧
          (∀ (a : J) (d : D) (m : J →₀ ℕ) (r : ℕ),
            numPair ξ d.1 • genusZeroFundamentalSolution B φC odd cor (φC a) (odd a) d m (r + 1) =
              Mapply (star (lift₂ ξ) (Pi.single a 1)) d m (-(r : ℤ)) -
                ξH * genusZeroFundamentalSolution B φC odd cor (φC a) (odd a) d m r) := by
  intro Y A hA L φ deg hφ hunit N J TY H D g dτ ε QDM hT V star nablaQ ω
    compareQ φC odd coeffs C₂ lift₂ numPair B cor hIn Mapply
  letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal Y.structureMap ω
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  letI : SmoothOfRelativeDimension N Y.over.hom := inferInstanceAs
    (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let e := DirectSum.congrLinearEquiv fun n => (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
  let b := (quantumPoincareBasis Y φ).1.map e
  have hb (j : J) : ∃ a, b j = DirectSum.of _ (deg j) a := by
    obtain ⟨a, ha⟩ := quantumPoincareBasis_homogeneous Y φ deg hφ j
    unfold b e
    rw [Module.Basis.map_apply, ha, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
    exact ⟨_, rfl⟩
  have he : φC = ⇑b := by
    funext j
    refine (quantumPoincareBasis_fundamentalSolution Y φ j).2.trans ?_
    unfold b
    rw [Module.Basis.map_apply, complexBettiToTauCeti_eq_symm_congr]
    rfl
  unfold Mapply
  rw [he]
  constructor
  · intro f d m
    apply fundamentalSolutionTangentCoefficient_finite_support
    intro o u v
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
    letI : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension N Y.over.hom)
    letI : SmoothOfRelativeDimension N Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension N Y.over.hom)
    refine ⟨max 0 ((N : ℤ) + numericalTangentFirstChernDegree (k := ℂ)
      (X := Y.over.left) N u + v.degree), ?_⟩
    intro r hr
    exact ordinaryFundamentalSolution_above Y N cor hIn b deg hb odd o u v r (by omega) (by omega)
  intro ξ ξH
  let E : D →+ ℂ := (numPair ξ).comp D.subtype
  let X : H →ₗ[ℂ] H := LinearMap.mulLeft ℂ ξH
  let par := fun t => decide (deg t % 2 = 1)
  let S (o : J) (u : D) (v : J →₀ ℕ) :=
    b.repr (∑ i : J, b.repr (DirectSum.of _ 2 ξ) i • bulkProdOrd Y b par B cor (b i) (par i) (b o) u v)
  have ho : odd = par := by funext t; simp only [odd, par, Nat.odd_iff]
  have basis (a : J) (d : D) (m : J →₀ ℕ) (r : ℕ) :
      E d • genusZeroFundamentalSolution B b odd cor (b a) (odd a) d m (r + 1) =
        fundamentalSolutionTangentCoefficient B b odd cor b odd
          (fun u v => (S a u v).mapDomain (fun l => (l, 0))) d m (-(r : ℤ)) -
        X (genusZeroFundamentalSolution B b odd cor (b a) (odd a) d m r) := by
    rw [ho]
    have hh := genusZeroFundamentalSolution_divisor_basis_form Y b deg par (fun _ => rfl)
      hb B cor hIn ω ξ E
      (fun u k xs h => ordinaryCor_string Y B cor hIn u k xs h)
      (fun u k xs h y => ordinaryCor_divisor Y B cor hIn u k ξ xs h y)
      ⟨ordinaryCor_zero_three_zero Y B cor hIn, ordinaryCor_zero_three_succ Y B cor hIn⟩
      (ordinaryPairing_even_mul_left Y B cor hIn (q := 2) (by decide) ξ) a d m r
    dsimp only at hh
    simp only [← bulkProdOrd_def Y b par B cor] at hh
    refine hh.trans (congrArg₂ (· - ·) ?_ ?_)
    · refine congrArg (fun p => fundamentalSolutionTangentCoefficient B b par cor b par p d m (-(r : ℤ))) ?_
      funext u v
      dsimp only [S, J, D]
    · rfl
  have prod (u : D) (v : J →₀ ℕ) := qdmCoefficients_divisor Y A hA L φ deg hφ hunit B cor hIn ξ u v
  constructor
  · intro f d m i
    refine fundamentalSolutionTangentCoefficient_connection B b odd cor b odd E X S
      (fun a u v _ r => basis a u v r) (coeffs f) (coeffs (nablaQ ξ f)) ?_ d m i
    intro u v hv
    have hs : TauCeti.OddSquarefree ε v :=
      TauCeti.oddSquarefree_iff.mpr (fun t ht => hv t (decide_eq_true (ZMod.natCast_eq_one_iff_odd.mp ht)))
    have hp := (prod u v).2 hs f
    dsimp only at hp
    refine (qdmCoefficients_nablaQ Y A hA L φ deg hφ hunit ξ f u v hs).trans
      (congrArg (_ + ·) ?_)
    simpa only [S, b, e, par, odd, coeffs, star, lift₂] using hp
  · intro a d m r
    have hc : coeffs (star (lift₂ ξ) (Pi.single a 1)) =
        fun u v => (S a u v).mapDomain (fun l => (l, 0)) :=
      by
        funext u v
        have hp := (prod u v).1 a
        dsimp only at hp
        simpa only [S, b, e, par, coeffs, star, lift₂] using hp
    rw [hc]
    exact basis a d m r

end HodgeAtoms
