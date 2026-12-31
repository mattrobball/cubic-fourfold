module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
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

/-- Pullback preserves the rational hyperplane class. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.h_chern"]
theorem projectiveHyperplaneChern (m : ℕ) :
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
    pull 2 (h (m + 1)) = h m := by
  intro A Y P T projMap N L R H h jScheme j pull unit cup
  haveI : SmoothOfRelativeDimension m (Y m).hom := projective_space_smooth_relative_dimension m
  haveI : SmoothOfRelativeDimension (m+1) (Y (m+1)).hom := projective_space_smooth_relative_dimension (m+1)
  haveI : SecondCountableTopology (P m) := ChartedSpace.secondCountable_of_sigmaCompact (Fin m → ℂ) (P m)
  haveI : SecondCountableTopology (P (m+1)) := ChartedSpace.secondCountable_of_sigmaCompact (Fin (m+1) → ℂ) (P (m+1))
  haveI : (L m).IsContMDiff 𝓘(ℂ, Fin m → ℂ) ω := (algebraicLineBundleCore_isHolomorphic (Y m) (N m)).1 m
  haveI : (L (m+1)).IsContMDiff 𝓘(ℂ, Fin (m+1) → ℂ) ω := (algebraicLineBundleCore_isHolomorphic (Y (m+1)) (N (m+1))).1 (m+1)
  obtain ⟨hj_hol, _, _, _, _, _, hrest⟩ := line_bundle_pullback m
  have hG := hrest.2.2.2
  obtain ⟨ψ, hψ, hψinv⟩ := hG
  let jAlg : Y m ⟶ Y (m + 1) := Over.homMk jScheme (Limits.pullback.lift_fst _ _ _)
  have hj_hol' : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (m+1) → ℂ) ω (Point.map jAlg) :=
    complexPoint_map_contMDiff (Y m) (Y (m+1)) jAlg m (m+1)
  let jHol : C^ω⟮𝓘(ℂ, Fin m → ℂ), P m; 𝓘(ℂ, Fin (m + 1) → ℂ), P (m + 1)⟯ := ⟨Point.map jAlg, hj_hol'⟩
  have h_pull := integralFirstChernClass_pullback m (m+1) (P m) (P (m+1)) jHol (L (m+1)).Fiber
  have h_iso := integralFirstChernClass_of_bundleEquiv m (P m) ((jHol : P m → P (m+1)) *ᵖ (L (m+1)).Fiber) (L m).Fiber ψ hψinv
  have h_chern_eq : integralFirstChernClass m (P m) (L m).Fiber =
      AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom ⟨(jHol : P m → P (m+1)), jHol.contMDiff.continuous⟩) (integralFirstChernClass (m+1) (P (m+1)) (L (m+1)).Fiber) := by
    rw [← h_iso, h_pull]
  have h_def_m : h m = (integralCoefficientMap (T m) 2).hom ((cochainModelComparison ℤ (T m) 2).hom (integralFirstChernClass m (P m) (L m).Fiber)) := rfl
  have h_def_m1 : h (m+1) = (integralCoefficientMap (T (m+1)) 2).hom ((cochainModelComparison ℤ (T (m+1)) 2).hom (integralFirstChernClass (m+1) (P (m+1)) (L (m+1)).Fiber)) := rfl
  have h_pull_eq : pull 2 (h (m+1)) = h m := by
    rw [h_def_m1, h_def_m]
    have h_nat := integralCoefficientMap_cochainModelComparison_natural 2 j (integralFirstChernClass (m+1) (P (m+1)) (L (m+1)).Fiber)
    have h_cohom : AlgebraicTopology.Singular.cohomologyMap ℤ 2 j (integralFirstChernClass (m+1) (P (m+1)) (L (m+1)).Fiber) = integralFirstChernClass m (P m) (L m).Fiber := by
      have hj_eq : j = TopCat.ofHom ⟨(jHol : P m → P (m+1)), jHol.contMDiff.continuous⟩ := rfl
      rw [hj_eq]
      exact h_chern_eq.symm
    have h_nat2 := h_nat
    rw [h_cohom] at h_nat2
    -- h_nat2 is an equality in AddCommGrpCat; the goal is in ModuleCat, but they are definitionally the same via forget
    -- Use ModuleCat.hom_ext to reduce to underlying AddCommGroup equality
    -- h_nat2 is `h m = forget(pull) (h (m+1))` in AddCommGrpCat; the goal is in ModuleCat but they coincide
    -- Since `ModuleCat.of ℚ ℚ`'s underlying AddCommGroup is `ℚ`, the equality is definitional
    have h_eq : pull 2 (h (m+1)) = h m := by
      -- Use AddCommGrpCat ext to convert
      have h_forget : (forget₂ (ModuleCat ℚ) AddCommGrpCat).map (pull 2) (h (m+1)) = h m := h_nat2.symm
      -- The forgetful functor is identity on underlying types, so this is definitionally the goal
      exact h_forget
    exact h_eq
  exact h_pull_eq

end HodgeAtoms
