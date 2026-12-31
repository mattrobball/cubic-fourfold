module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_complex_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_hodge_riemann
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.native_integral_cup_evaluation_comparison.native_kronecker_dual_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_form.api
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.Finsupp.Interval
import Mathlib.LinearAlgebra.DirectSum.Finite
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Defs

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The complex Lefschetz form of an ample class is left nondegenerate on degree-two cohomology
of a smooth connected projective variety of dimension `N ≥ 2`, by hard Lefschetz and
Poincaré duality in complementary degrees. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.form_nondegenerate"]
theorem liebermanFormNondegenerate
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (hN : 2 ≤ N) (A : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left) (hA : IsAmple X.left A) :
    let T := TopCat.of (ComplexPoint X)
    let ample := (integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass X N A))
    let B := liebermanLefschetzForm ℂ T N hN (rationalToComplexCohomology T 2 ample)
      (rationalFundamentalClass N X)
    ∀ v, (∀ w, B v w = 0) → v = 0 := by
  intro T ample B v hv
  classical
  haveI : Smooth X.hom := SmoothOfRelativeDimension.smooth N X.hom
  haveI : IsGrothendieckProjective X.hom := projectiveToGrothendieckProjective X.hom
  haveI : IsProper X.hom := IsGrothendieckProjective.isProper X.hom
  haveI : IsProjective (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (IsProjective X.hom)
  haveI : Smooth (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    SmoothOfRelativeDimension.smooth N X.hom
  haveI : IsGrothendieckProjective (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    projectiveToGrothendieckProjective _
  haveI : SmoothOfRelativeDimension N (Over.mk (X.left ↘ Spec (CommRingCat.of ℂ))).hom :=
    inferInstanceAs (SmoothOfRelativeDimension N X.hom)
  have hHard : Function.Bijective
      (fun a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 =>
        T.singularCup ℚ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom
          (2 * (N - 2)) 2 (2 * N - 2) (by omega)
          ((singularCohomologyCupPower T ample).1 (N - 2)) a) :=
    hardLefschetzH2ToTopMinusTwo X.left N hN A hA
  have hfin : ∀ n : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology n) :=
    finiteDimensional_singularHomology_smoothProjectiveComplexPoint X
  have hCup : ∀ (p q n : ℕ) (h : p + q = n)
      (u : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (w : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      rationalToComplexCohomology T n
          (T.singularCup ℚ (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom p q n h u w) =
        T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom p q n h
          (rationalToComplexCohomology T p u) (rationalToComplexCohomology T q w) := by
    rintro p q _ rfl u w
    exact singularCoefficientChange_cup T (algebraMap ℚ ℂ) p q u w
  have hPow : ∀ (u : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
      (k : ℕ),
      rationalToComplexCohomology T (2 * k) ((singularCohomologyCupPower T u).1 k) =
        (singularCohomologyCupPower T (rationalToComplexCohomology T 2 u)).1 k := by
    intro u k
    induction k with
    | zero =>
      rw [(singularCohomologyCupPower T u).2.1,
        (singularCohomologyCupPower T (rationalToComplexCohomology T 2 u)).2.1]
      dsimp only [Nat.mul_zero]
      erw [← TopCat.singularCohomologyZeroOne_def (k := ℚ) T,
        ← TopCat.singularCohomologyZeroOne_def (k := ℂ) T]
      exact ChernPairing.changeQC_zeroOne T
    | succ k ih =>
      rw [(singularCohomologyCupPower T u).2.2.1 k,
        (singularCohomologyCupPower T (rationalToComplexCohomology T 2 u)).2.2.1 k,
        hCup (2 * k) 2 (2 * (k + 1)) (by ring), ih]
  have hCupC := complexSingularCup_bijective_of_rational T hfin (2 * (N - 2)) 2 (2 * N - 2)
    (by omega) ((singularCohomologyCupPower T ample).1 (N - 2)) hHard
  have hLC : Function.Bijective
      (fun a : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 =>
        T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom
          (2 * (N - 2)) 2 (2 * N - 2) (by omega)
          ((singularCohomologyCupPower T (rationalToComplexCohomology T 2 ample)).1
            (N - 2)) a) := by
    rw [← hPow ample (N - 2)]
    exact hCupC
  set Lv : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * N - 2) :=
    T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
      (2 * (N - 2)) 2 (2 * N - 2) (by omega)
      ((singularCohomologyCupPower T (rationalToComplexCohomology T 2 ample)).1 (N - 2)) v
    with hLvdef
  by_contra hv0
  have hLv : Lv ≠ 0 := by
    intro h
    apply hv0
    apply hLC.injective
    show Lv = T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
      (MonoidalCategory.leftUnitor _).hom
      (2 * (N - 2)) 2 (2 * N - 2) (by omega)
      ((singularCohomologyCupPower T (rationalToComplexCohomology T 2 ample)).1 (N - 2)) 0
    rw [h]
    exact (map_zero _).symm
  have ht : ∀ (m : ℕ) (hm : m = 2 * N)
      (a : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * N - 2))
      (b : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (c : Singular.Homology ℂ T (2 * N)),
      (T.singularKronecker ℂ m
        (T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom (2 * N - 2) 2 m
          ((by omega : 2 * N - 2 + 2 = 2 * N).trans hm.symm) a b)).hom (hm.symm ▸ c) =
      (T.singularKronecker ℂ (2 * N)
        (T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom (2 * N - 2) 2 (2 * N) (by omega) a b)).hom c := by
    intro m hm a b c
    subst hm
    rfl
  obtain ⟨hT2, hCompact, hReal, o, cY, hcY, hcZeq, hnondeg1, hnondeg2⟩ :=
    (topological_duality N X).2.2.2.2 (2 * N - 2) 2 (by omega)
  dsimp only [] at hcZeq hnondeg1
  have hCeq : (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T (2 * N) cY =
      (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T (2 * N)
        ((TauCeti.uliftIntHomologyIso T (2 * N)).hom
          (o.fundamentalClass (Module.finrank_fin_fun ℝ))) :=
    congrArg _ hcZeq.symm
  have hform : ∀ x y : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      B x y = mixedKroneckerPairing ℂ T (2 * N)
        (T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom
          (2 * (N - 2)) 4 (2 * N) (by omega)
          ((singularCohomologyCupPower T (rationalToComplexCohomology T 2 ample)).1 (N - 2))
          (T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom 2 2 4 rfl x y))
        (rationalFundamentalClass N X) := by
    intro x y
    exact liebermanLefschetzForm_apply ℂ T N hN _ _ x y
  have hassoc : ∀ x y : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom
          (2 * (N - 2)) 4 (2 * N) (by omega)
          ((singularCohomologyCupPower T (rationalToComplexCohomology T 2 ample)).1 (N - 2))
          (T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom 2 2 4 rfl x y) =
        T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom (2 * N - 2) 2 (2 * N) (by omega)
          (T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom
            (2 * (N - 2)) 2 (2 * N - 2) (by omega)
            ((singularCohomologyCupPower T (rationalToComplexCohomology T 2 ample)).1
              (N - 2)) x) y := by
    intro x y
    exact (TopCat.singularCup_assoc_unit T ℂ
      (show 2 * (N - 2) + 2 = 2 * N - 2 by omega)
      (show 2 * N - 2 + 2 = 2 * N by omega)
      (show (2 : ℕ) + 2 = 4 from rfl)
      (show 2 * (N - 2) + 4 = 2 * N by omega)
      _ x y).symm
  obtain ⟨w, hw⟩ := hnondeg1 _ hLv
  refine hw ?_
  have hn := nativeKroneckerDualEvaluation ℂ T (2 * N - 2 + 2)
    (T.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
      (MonoidalCategory.leftUnitor _).hom (2 * N - 2) 2 (2 * N - 2 + 2) rfl Lv w)
    ((by omega : 2 * N - 2 + 2 = 2 * N).symm ▸
      (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T (2 * N)
        ((TauCeti.uliftIntHomologyIso T (2 * N)).hom
          (o.fundamentalClass (Module.finrank_fin_fun ℝ))))
  dsimp only [] at hn
  rw [hn]
  have ht' := ht (2 * N - 2 + 2) (by omega) Lv w
    ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T (2 * N)
      ((TauCeti.uliftIntHomologyIso T (2 * N)).hom
        (o.fundamentalClass (Module.finrank_fin_fun ℝ))))
  refine ht'.trans ?_
  rw [hLvdef, ← hCeq,
    ← mixedKroneckerPairing_rationalFundamentalClass_eq_of_intFundamentalClass N X cY hcY _]
  exact (congrArg (fun z => mixedKroneckerPairing ℂ T (2 * N) z
    (rationalFundamentalClass N X)) (hassoc v w).symm).trans
    ((hform v w).symm.trans (hv w))

end HodgeAtoms
