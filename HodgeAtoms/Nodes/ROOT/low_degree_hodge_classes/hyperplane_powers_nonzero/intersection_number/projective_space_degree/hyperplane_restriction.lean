module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.h_point
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.h_chern
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The last-coordinate hyperplane inclusion preserves the rational first Chern class of
the Serre twisting line bundle, the cup product, the unit, and all hyperplane cup powers. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction"]
theorem projectiveHyperplaneRestriction (m : ℕ) :
    let A (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) (ULift ℤ)
    let Y (d : ℕ) : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
    letI (d : ℕ) : SmoothOfRelativeDimension d (Y d).hom :=
      projective_space_smooth_relative_dimension d
    let P (d : ℕ) : Type := ComplexPoint (Y d)
    let T (d : ℕ) : TopCat := TopCat.of (P d)
    letI (d : ℕ) : SecondCountableTopology (P d) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (P d)
    let projMap (d : ℕ) : (Y d).left ⟶ Proj (A d) :=
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A d)))
    letI (d : ℕ) : TauCeti.SheafOfModules.IsInvertible (R := (Proj (A d)).ringCatSheaf)
        (Proj.twistingSheaf (A d) 1) :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : Fin (d + 1) => MvPolynomial.X i)
        (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i))
        (ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top d) 1
    let N (d : ℕ) : TauCeti.AlgebraicGeometry.InvertibleSheaf (Y d).left :=
      ⟨(Scheme.Modules.pullback (projMap d)).obj (Proj.twistingSheaf (A d) 1),
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
          (projMap d) (Proj.twistingSheaf (A d) 1)⟩
    let L (d : ℕ) := generalAnalyticLineBundle (Y d) (N d)
    letI (d : ℕ) : (L d).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic (Y d) (N d)).1 d
    let R := ModuleCat.of ℚ ℚ
    let H (d k : ℕ) := (T d).singularCohomology R ℚ R k
    let h (d : ℕ) : H d 2 :=
      (integralCoefficientMap (T d) 2).hom
        ((cochainModelComparison ℤ (T d) 2).hom
          (sheafSingularComparisonWithChernClass d (P d) (L d).Fiber).2)
    let jScheme : (Y m).left ⟶ (Y (m + 1)).left :=
      Limits.pullback.map
        (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A m)))
        (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A (m + 1))))
        (𝟙 _) (ProjectiveSpace.hyperplane m (ULift ℤ)) (𝟙 _)
        (by simp) (Limits.terminal.hom_ext _ _)
    let j : T m ⟶ T (m + 1) :=
      TopCat.ofHom (Point.continuousMap (Over.homMk jScheme (Limits.pullback.lift_fst _ _ _)))
    let pull (k : ℕ) := TopCat.singularCohomologyMap (R := R) (k := ℚ) (M := R) j k
    let unit (d : ℕ) : H d 0 :=
      TopCat.singularCohomologyZeroOne (k := ℚ) (T d)
    let cup (d p q : ℕ) :=
      (T d).singularCup ℚ (λ_ R).inv (λ_ R).hom p q (p + q) rfl
    h 0 = 0 ∧
      pull 2 (h (m + 1)) = h m ∧
      pull 0 (unit (m + 1)) = unit m ∧
      (∀ (p q : ℕ) (a : H (m + 1) p) (b : H (m + 1) q),
        pull (p + q) (cup (m + 1) p q a b) = cup m p q (pull p a) (pull q b)) ∧
      (∀ k : ℕ, pull (2 * k) ((singularCohomologyCupPower (T (m + 1)) (h (m + 1))).1 k) =
        (singularCohomologyCupPower (T m) (h m)).1 k) := by
  intro A Y P T projMap N L R H h jScheme j pull unit cup
  have hPoint : h 0 = 0 := projectiveHyperplanePoint m
  have hChern : pull 2 (h (m + 1)) = h m := projectiveHyperplaneChern m
  have hUnit : pull 0 (unit (m + 1)) = unit m :=
    TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℚ) j
  have hCup (p q : ℕ) (a : H (m + 1) p) (b : H (m + 1) q) :
      pull (p + q) (cup (m + 1) p q a b) = cup m p q (pull p a) (pull q b) :=
    (TopCat.singularCup_naturality j ℚ _ _ p q (p + q) rfl a b).symm
  have hPower (k : ℕ) :
      pull (2 * k) ((singularCohomologyCupPower (T (m + 1)) (h (m + 1))).1 k) =
        (singularCohomologyCupPower (T m) (h m)).1 k := by
    induction k with
    | zero =>
      have hz1 : (singularCohomologyCupPower (T (m + 1)) (h (m + 1))).1 0 = unit (m + 1) := by
        rw [(singularCohomologyCupPower (T (m + 1)) (h (m + 1))).2.1]
        exact (TopCat.singularCohomologyZeroOne_def (T (m + 1))).symm
      have hz2 : (singularCohomologyCupPower (T m) (h m)).1 0 = unit m := by
        rw [(singularCohomologyCupPower (T m) (h m)).2.1]
        exact (TopCat.singularCohomologyZeroOne_def (T m)).symm
      rw [hz1, hz2]
      exact hUnit
    | succ k ih =>
      have step1 : (singularCohomologyCupPower (T (m + 1)) (h (m + 1))).1 (k + 1) =
          cup (m + 1) (2 * k) 2
            ((singularCohomologyCupPower (T (m + 1)) (h (m + 1))).1 k) (h (m + 1)) :=
        (singularCohomologyCupPower (T (m + 1)) (h (m + 1))).2.2.1 k
      have step2 : (singularCohomologyCupPower (T m) (h m)).1 (k + 1) =
          cup m (2 * k) 2
            ((singularCohomologyCupPower (T m) (h m)).1 k) (h m) :=
        (singularCohomologyCupPower (T m) (h m)).2.2.1 k
      rw [step1, step2]
      have hc := hCup (2 * k) 2
        ((singularCohomologyCupPower (T (m + 1)) (h (m + 1))).1 k) (h (m + 1))
      rw [ih, hChern] at hc
      rw [← step2]
      exact hc
  exact ⟨hPoint, hChern, hUnit, hCup, hPower⟩

end HodgeAtoms
