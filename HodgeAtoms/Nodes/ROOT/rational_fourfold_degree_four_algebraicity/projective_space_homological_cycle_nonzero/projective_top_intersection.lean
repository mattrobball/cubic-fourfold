module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_chart_fundamental_class.api
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.point_integral.projective_zero_unit_integral

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory MonoidalCategory TauCeti
open scoped Manifold ContDiff

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- On complex projective `d`-space, the `d`-th cup power of the rational exponential-sequence
first Chern class of the Serre twisting sheaf pairs to one with the rationalized
complex-oriented fundamental class. -/
theorem projectiveSpaceHyperplanePowerIntegral (d : ℕ) :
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
    let LN (d : ℕ) := generalAnalyticLineBundle (Y d) (N d)
    letI (d : ℕ) : (LN d).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic (Y d) (N d)).1 d
    let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let res : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
      ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let coeff : Z ⟶ res.obj R :=
      ModuleCat.ofHom
        ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
          ULift.moduleEquiv.toLinearMap)
    let H (d k : ℕ) := (T d).singularCohomology R ℚ R k
    let hN (d : ℕ) : H d 2 :=
      (integralCoefficientMap (T d) 2).hom
        ((cochainModelComparison ℤ (T d) 2).hom
          (sheafSingularComparisonWithChernClass d (P d) (LN d).Fiber).2)
    let pToCP (d : ℕ) : TopCat.of (Projectivization ℂ (Fin (d + 1) → ℂ)) ⟶ T d :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := d),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := d)⟩
    let fundInt (d : ℕ) :
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).obj Z).obj (T d) :=
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).obj Z).map (pToCP d)).hom
        (projectiveChartFundamentalClass d)
    let fundRat (d : ℕ) :
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * d)).obj R).obj (T d) :=
      ((Functor.singularHomologyFunctorObjCompIso res R (2 * d)).inv.app (T d)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).map coeff).app (T d)).hom
          (fundInt d))
    let intd (d : ℕ) (c : H d (2 * d)) : ℚ :=
      ((T d).singularKronecker (R := R) (M := R) ℚ (2 * d) c).hom (fundRat d)
    intd d ((singularCohomologyCupPower (T d) (hN d)).1 d) = 1 := by
  intro A Y P T projMap N LN R Z res coeff H hN pToCP fundInt fundRat intd
  have hStep (n : ℕ) :
      intd (n + 1) ((singularCohomologyCupPower (T (n + 1)) (hN (n + 1))).1 (n + 1)) =
      intd n ((singularCohomologyCupPower (T n) (hN n)).1 n) := by
    have hpow := (singularCohomologyCupPower (T (n + 1)) (hN (n + 1))).2.2.1 n
    have hcomm :
        (T (n + 1)).singularCup ℚ (λ_ R).inv (λ_ R).hom (2 * n) 2 (2 * (n + 1)) (by omega)
            ((singularCohomologyCupPower (T (n + 1)) (hN (n + 1))).1 n) (hN (n + 1)) =
        (T (n + 1)).singularCup ℚ (λ_ R).inv (λ_ R).hom 2 (2 * n) (2 * (n + 1)) (by omega)
            (hN (n + 1)) ((singularCohomologyCupPower (T (n + 1)) (hN (n + 1))).1 n) := by
      have hμ : (β_ R R).hom ≫ (λ_ R).hom = (λ_ R).hom := by
        change (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ (λ_ _).hom = (λ_ _).hom
        rw [braiding_tensorUnit_left, unitors_equal]
        simp
      have hc := TopCat.singularCup_gradedComm_tensorUnit (T (n + 1)) ℚ hμ
        (p := 2) (q := 2 * n) (n := 2 * (n + 1)) (by omega)
        (hN (n + 1)) ((singularCohomologyCupPower (T (n + 1)) (hN (n + 1))).1 n)
      have hsign : (-1 : ℤ) ^ (2 * (2 * n)) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hsign, one_zsmul] at hc
      exact hc
    rw [hpow, hcomm]
    have hint := (projectiveHyperplaneIntegral n).1
      ((singularCohomologyCupPower (T (n + 1)) (hN (n + 1))).1 n)
    have hrest := (projectiveHyperplaneRestriction n).2.2.2.2 n
    exact hint.trans (congrArg (intd n) hrest)
  have hBase : intd 0 ((singularCohomologyCupPower (T 0) (hN 0)).1 0) = 1 := by
    dsimp only [intd]
    rw [(singularCohomologyCupPower (T 0) (hN 0)).2.1]
    simpa only [P, T, R, Z, res, coeff, pToCP, fundRat, fundInt,
      projectiveChartFundamentalClass_def, pow_zero, one_smul] using projective_zero_unit_integral
  have hInd (n : ℕ) : intd n ((singularCohomologyCupPower (T n) (hN n)).1 n) = 1 := by
    induction n with
    | zero => exact hBase
    | succ n ih => exact (hStep n).trans ih
  exact hInd d

end HodgeAtoms
