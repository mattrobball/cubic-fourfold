module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.mixed_pairing_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.coefficient_cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.cap_pow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.kronecker_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.def.geometry.ample_integral_curve_positive_euler_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import Other.AlgebraicGeometry.SmoothProjectiveVariety
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Chow
open Topology TopologicalSpace AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct Classical MonoidalCategory

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

/-- Extension of coefficients from rational to complex cohomology is injective. -/
theorem rationalToComplexCohomology_injective' (T : TopCat.{0}) (n : ℕ) :
    Function.Injective (rationalToComplexCohomology T n) := by
  let e (K : Type) [Field K] := (HomologicalComplex.homologyFunctor (ModuleCat.{0} K)
    (ComplexShape.up ℕ) n).mapIso (singularCochainULiftIso K T).1
  intro x y h
  rw [HodgeAtoms.rationalToComplexCohomology_apply,
    HodgeAtoms.rationalToComplexCohomology_apply] at h
  apply (e ℚ).symm.toLinearEquiv.injective
  apply HodgeAtoms.singularCoefficientChange_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective T n
  apply (e ℂ).toLinearEquiv.injective
  exact h

/-- The complex image of an integral cohomology class is the complexification of its rational
image. -/
theorem rationalToComplexCohomology_integralCoefficientMap' (T : TopCat.{0}) (n : ℕ)
    (a : Cohomology ℤ T n) :
    rationalToComplexCohomology T n
        ((HodgeAtoms.integralCoefficientMap T n).hom
          ((HodgeAtoms.cochainModelComparison ℤ T n).hom a)) =
      HodgeAtoms.complexIntegralClass T n a := by
  have h1 := HodgeAtoms.rationalToComplexCohomology_apply T n
      ((HodgeAtoms.integralCoefficientMap T n).hom
        ((HodgeAtoms.cochainModelComparison ℤ T n).hom a))
  rw [h1, HodgeAtoms.complexIntegralClass_eq T n a]
  rfl

/-- The complexification of the unit rational cohomology class is the complex unit class. -/
theorem rationalToComplexCohomology_zero_one' (T : TopCat.{0}) :
    rationalToComplexCohomology T 0 (T.singularCohomologyZeroOne (k := ℚ)) =
      T.singularCohomologyZeroOne (k := ℂ) :=
  HodgeAtoms.ChernPairing.changeQC_zeroOne T

/-- The unit class with rational or complex coefficients is nonzero whenever the space is
nonempty. -/
theorem singularCohomologyZeroOne_ne_zero' (T : TopCat.{0}) [Nonempty T] (K : Type) [Field K] :
    T.singularCohomologyZeroOne (k := K) ≠ 0 := by
  intro h0
  obtain ⟨x⟩ := ‹Nonempty T›
  have h := TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (X := T) (k := K) x
  rw [h0, map_zero] at h
  exact zero_ne_one h

/-- There is an ample invertible sheaf on a smooth integral projective complex variety. -/
theorem exists_ample_invertibleSheaf_of_smooth_projective
    (T : Over (Spec (.of ℂ))) (d : ℕ)
    [AlgebraicGeometry.IsIntegral T.left] [IsProjective T.hom]
    [SmoothOfRelativeDimension d T.hom] :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf T.left,
      HodgeAtoms.IsAmple T.left L := by
  letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  haveI : Smooth T.hom := SmoothOfRelativeDimension.smooth d T.hom
  haveI : IsLocallyNoetherian T.left :=
    (AlgebraicGeometry.isNoetherian_of_isProjective T).toIsLocallyNoetherian
  let V : SmoothProjectiveComplexVariety :=
    { scheme := T.left
      structureMap := T.hom }
  have hG := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective V
  haveI : IsGrothendieckProjective (T.left ↘ Spec (.of ℂ)) := hG
  exact HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ T.left

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack

/-- In dimension zero the zeroth cup power of any class is the nonzero unit class. -/
theorem cupPower_zero_ne_zero
    (T : Over (Spec (.of ℂ))) (d : ℕ) (hd : d = 0)
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [Smooth T.hom] [SmoothOfRelativeDimension d T.hom] [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    (hSepT : T.left.IsSeparated)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf T.left) :
    (HodgeAtoms.singularCohomologyCupPower (TopCat.of (ComplexPoint T))
      (rationalToComplexCohomology (TopCat.of (ComplexPoint T)) 2
        (show (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) 2 from
          rationalAlgebraicLineBundleFirstChernClass T hSepT L))).1 d ≠ 0 := by
  classical
  let TT := TopCat.of (ComplexPoint T)
  let P : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass T hSepT L
  let c := rationalToComplexCohomology TT 2 P
  have hpow : (HodgeAtoms.singularCohomologyCupPower TT c).1 d =
      rationalToComplexCohomology TT (2 * d) ((HodgeAtoms.singularCohomologyCupPower TT P).1 d) := by
    have hcp := HodgeAtoms.coefficient_cup_power TT P d
    simp only [HodgeAtoms.rationalToComplexCohomology_apply] at hcp ⊢
    exact hcp.symm
  subst hd
  rw [hpow]
  have hzero : (HodgeAtoms.singularCohomologyCupPower TT P).1 0 =
      TT.singularCohomologyZeroOne (k := ℚ) := by
    rw [(HodgeAtoms.singularCohomologyCupPower TT P).2.1]
    exact (TopCat.singularCohomologyZeroOne_def (X := TT) (k := ℚ)).symm
  rw [hzero, rationalToComplexCohomology_zero_one']
  haveI : Nonempty (ComplexPoint T) := inferInstance
  exact singularCohomologyZeroOne_ne_zero' TT ℂ

/-- On a smooth projective curve, the complexified first Chern class of an ample line bundle is
nonzero. -/
theorem c1_ne_zero_of_curve_ample
    (T : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [Smooth T.hom] [SmoothOfRelativeDimension 1 T.hom] [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    (hSepT : T.left.IsSeparated)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf T.left)
    (hL : HodgeAtoms.IsAmple T.left L) :
    rationalToComplexCohomology (TopCat.of (ComplexPoint T)) 2
      (show (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) 2 from
        rationalAlgebraicLineBundleFirstChernClass T hSepT L) ≠ 0 := by
  classical
  let TT := TopCat.of (ComplexPoint T)
  letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  haveI : LocallyOfFiniteType T.hom :=
    inferInstanceAs (LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)))
  haveI : Smooth T.hom := SmoothOfRelativeDimension.smooth 1 T.hom
  haveI : SmoothOfRelativeDimension 1 (T.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 T.hom)
  haveI : IsProper (T.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper T.hom)
  haveI : QuasiCompact T.hom := inferInstance
  haveI : IsSeparated T.hom := inferInstance
  haveI : T2Space (ComplexPoint T) := HodgeAtoms.separated_analytic_points_t2 T
  haveI : SecondCountableTopology (ComplexPoint T) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable T
  have hrat := HodgeAtoms.rationalFirstChern_eq_of_constantDimension T 1 hSepT L
  have hc : rationalToComplexCohomology TT 2
      (show TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 from
        rationalAlgebraicLineBundleFirstChernClass T hSepT L) =
      HodgeAtoms.complexIntegralClass TT 2
        (HodgeAtoms.algebraicLineBundleFirstChernClass T 1 L) := by
    rw [hrat]
    exact rationalToComplexCohomology_integralCoefficientMap' TT 2
      (HodgeAtoms.algebraicLineBundleFirstChernClass T 1 L)
  rw [hc]
  intro h0
  -- Positivity of the Euler degree.
  let V : SmoothProjectiveComplexVariety :=
    { scheme := T.left
      structureMap := T.hom }
  haveI : T.left.IsCurveOver ℂ :=
    AlgebraicGeometry.Scheme.IsCurveOver.of_smooth ℂ T.left
  have hpos : 0 < ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (𝟙 T.left)).obj L).eulerDegree ℂ :=
    HodgeAtoms.eulerDegree_pos_of_isAmple_restrict_integralProjectiveCurve
      V T.left (𝟙 T.left) inferInstance (by rfl) L hL
  have hpos' : 0 < L.eulerDegree ℂ := by
    let i := 𝟙 T.left
    have hmk : (TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)).eulerDegree ℂ =
        L.eulerDegree ℂ := by
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ L]
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk (f := i) L]
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso
        (k := ℂ) (X := T.left) (Y := T.left) i (by simp)
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)]
    rw [← hmk, TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ]
    exact hpos
  let c0 : Homology ℤ TT 2 :=
    Classical.choose (ExistsUnique.exists (HodgeAtoms.integral_complex_fundamental_class 1 T))
  have hnorm := HodgeAtoms.normalizedCurveDegree T L
  -- `hnorm` has the chosen fundamental class and the Euler degree.
  have hnorm' : (TT.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2
      ((HodgeAtoms.cochainModelComparison ℤ TT 2).hom
        (HodgeAtoms.algebraicLineBundleFirstChernClass T 1 L))).hom c0 = L.eulerDegree ℂ := by
    simpa [c0, TT] using hnorm
  have hbridge := HodgeAtoms.singularKronecker_complexIntegralClass_integralToComplexHomology TT 2
    (HodgeAtoms.algebraicLineBundleFirstChernClass T 1 L) c0
  have hzero := congrArg
    (fun z : TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 =>
      (TT.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 z).hom
        (HodgeAtoms.integralToComplexHomology TT 2 c0))
    h0
  simp only [map_zero, LinearMap.zero_apply] at hzero
  rw [hbridge, hnorm'] at hzero
  have hcast : ((L.eulerDegree ℂ : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hpos')
  exact hcast hzero


/-- Right unit law for the cup product with the constant `1` 0-cocycle, stated with the
module `ModuleCat.of K K` rather than `𝟙_`. -/
theorem singularCup_unit_right' {X : TopCat.{0}} {K : Type} [Field K] {p : ℕ}
    (h : p + 0 = p)
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p) :
    X.singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom p 0 p h a
      ((X.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
        (X.constSingularCocycle K (𝟙 (ModuleCat.of K K)))) = a := by
  refine TopCat.singularCup_constSingularCocycle_right X K
    (R := ModuleCat.of K K) (S := ModuleCat.of K K)
    (M := 𝟙_ (ModuleCat K)) (N := ModuleCat.of K K)
    (u := (λ_ (ModuleCat.of K K)).inv) (μ := (λ_ (ModuleCat.of K K)).hom)
    (e := 𝟙 (ModuleCat.of K K)) (η := 𝟙 (𝟙_ (ModuleCat K))) ?_ ?_ h a
  · simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact MonoidalCategory.unitors_inv_equal
  · rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact MonoidalCategory.unitors_equal

/-- In dimension at least two, hard Lefschetz gives a nonzero top cup power of an ample class. -/
theorem cupPower_ne_zero_of_dim_ge_two
    (T : Over (Spec (.of ℂ))) (d : ℕ) (hd : 2 ≤ d)
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [Smooth T.hom] [SmoothOfRelativeDimension d T.hom] [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    (hSepT : T.left.IsSeparated)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf T.left)
    (hL : HodgeAtoms.IsAmple T.left L) :
    let TT := TopCat.of (ComplexPoint T)
    let P : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      rationalAlgebraicLineBundleFirstChernClass T hSepT L
    let c := rationalToComplexCohomology TT 2 P
    (HodgeAtoms.singularCohomologyCupPower TT c).1 d ≠ 0 := by
  classical
  intro TT P c
  letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  haveI : LocallyOfFiniteType T.hom :=
    inferInstanceAs (LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)))
  haveI : SmoothOfRelativeDimension d (T.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension d T.hom)
  haveI : SmoothOfRelativeDimension d (Over.mk (T.left ↘ Spec (.of ℂ))).hom :=
    inferInstanceAs (SmoothOfRelativeDimension d T.hom)
  haveI : Smooth (T.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth T.hom)
  haveI : QuasiCompact T.hom := inferInstance
  haveI : IsSeparated T.hom := inferInstance
  haveI : T2Space (ComplexPoint T) := HodgeAtoms.separated_analytic_points_t2 T
  haveI : SecondCountableTopology (ComplexPoint T) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable T
  let V : SmoothProjectiveComplexVariety :=
    { scheme := T.left
      structureMap := T.hom }
  have hG := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective V
  haveI : IsGrothendieckProjective (T.left ↘ Spec (.of ℂ)) := hG
  -- Hard Lefschetz for the class `ω` of the integral Chern class.
  let ω : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (HodgeAtoms.integralCoefficientMap TT 2).hom
      ((HodgeAtoms.cochainModelComparison ℤ TT 2).hom
        (HodgeAtoms.algebraicLineBundleFirstChernClass T d L))
  have hωP : ω = P := by
    have hrat := HodgeAtoms.rationalFirstChern_eq_of_constantDimension T d hSepT L
    simpa [ω, P, TT] using hrat.symm
  have hall := HodgeAtoms.hardLefschetzAllDegrees T.left d hd L hL
    (d : ℤ) (by omega) (by omega)
  have hcast : ∀ (p₁ p₂ q₁ q₂ : ℕ) (hp : p₁ = p₂) (hq : q₁ = q₂)
      (h1 : 2 * d + p₁ = q₁) (h2 : 2 * d + p₂ = q₂),
      Function.Bijective
        (fun a : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p₁ =>
          TT.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
            (2 * d) p₁ q₁ h1 ((HodgeAtoms.singularCohomologyCupPower TT ω).1 d) a) →
      Function.Bijective
        (fun a : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p₂ =>
          TT.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
            (2 * d) p₂ q₂ h2 ((HodgeAtoms.singularCohomologyCupPower TT ω).1 d) a) := by
    rintro p _ q _ rfl rfl h1 h2 hbj
    exact hbj
  have hbij : Function.Bijective
      (fun a : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0 =>
        TT.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          (2 * d) 0 (2 * d) (by omega)
          ((HodgeAtoms.singularCohomologyCupPower TT ω).1 d) a) :=
    hcast (d - (d : ℤ).toNat) 0 (d + (d : ℤ).toNat) (2 * d)
      (by omega) (by omega) (by omega) (by omega) hall
  have hωpow_ne : (HodgeAtoms.singularCohomologyCupPower TT ω).1 d ≠ 0 := by
    intro h0
    haveI : Nonempty (ComplexPoint T) := inferInstance
    let u : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0 :=
      (HodgeAtoms.singularCohomologyCupPower TT ω).1 0
    have hu_eq : u = TT.singularCohomologyZeroOne (k := ℚ) := by
      dsimp only [u]
      rw [(HodgeAtoms.singularCohomologyCupPower TT ω).2.1]
      exact (TopCat.singularCohomologyZeroOne_def (X := TT) (k := ℚ)).symm
    have hunit : u ≠ 0 := by
      rw [hu_eq]
      exact singularCohomologyZeroOne_ne_zero' TT ℚ
    apply hunit
    apply hbij.1
    change TT.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
        (2 * d) 0 (2 * d) (by omega)
        ((HodgeAtoms.singularCohomologyCupPower TT ω).1 d) u =
      TT.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
        (2 * d) 0 (2 * d) (by omega)
        ((HodgeAtoms.singularCohomologyCupPower TT ω).1 d) 0
    rw [map_zero]
    have hu_expr : u =
        (ConcreteCategory.hom (HomologicalComplex.homologyπ
          (TopCat.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) TT) 0))
          (TT.constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ))) := by
      dsimp only [u]
      exact (HodgeAtoms.singularCohomologyCupPower TT ω).2.1
    rw [hu_expr]
    have hright := singularCup_unit_right' (X := TT) (K := ℚ)
      (h := (show 2 * d + 0 = 2 * d by omega))
      (a := (HodgeAtoms.singularCohomologyCupPower TT ω).1 d)
    exact hright.trans h0
  -- Compare with the rational cup power `P^d`, then complexify.
  have hpow : (HodgeAtoms.singularCohomologyCupPower TT c).1 d =
      rationalToComplexCohomology TT (2 * d)
        ((HodgeAtoms.singularCohomologyCupPower TT P).1 d) := by
    have hcp := HodgeAtoms.coefficient_cup_power TT P d
    simp only [HodgeAtoms.rationalToComplexCohomology_apply] at hcp ⊢
    exact hcp.symm
  rw [hpow]
  have hPpow_ne : (HodgeAtoms.singularCohomologyCupPower TT P).1 d ≠ 0 := by
    intro hP0
    apply hωpow_ne
    rw [hωP]
    exact hP0
  intro hc0
  apply hPpow_ne
  apply rationalToComplexCohomology_injective' TT (2 * d)
  simpa using hc0


/-- The first cup power is the class itself. -/
theorem cupPower_one_eq {X : TopCat.{0}} {K : Type} [Field K]
    (P : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2) :
    (HodgeAtoms.singularCohomologyCupPower X P).1 1 = P := by
  let H : ℕ → Type := fun n => X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n
  have h := (HodgeAtoms.singularCohomologyCupPower X P).2.2.2.1 1
  rw [pow_one] at h
  exact DirectSum.of_injective (β := H) (2 * 1) h

/-- For every smooth projective complex variety of dimension `d`, some ample line bundle has a
nonzero `d`-fold cup power of its complexified first Chern class. -/
theorem exists_ample_cupPower_ne_zero
    (T : Over (Spec (.of ℂ))) (d : ℕ)
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [Smooth T.hom] [SmoothOfRelativeDimension d T.hom] [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    (hSepT : T.left.IsSeparated) :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf T.left,
      HodgeAtoms.IsAmple T.left L ∧
        let TT := TopCat.of (ComplexPoint T)
        let P : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
          rationalAlgebraicLineBundleFirstChernClass T hSepT L
        let c := rationalToComplexCohomology TT 2 P
        (HodgeAtoms.singularCohomologyCupPower TT c).1 d ≠ 0 := by
  classical
  obtain ⟨L, hL⟩ := exists_ample_invertibleSheaf_of_smooth_projective T d
  rcases d with _ | _ | d'
  · refine ⟨L, hL, ?_⟩
    dsimp only
    exact cupPower_zero_ne_zero T 0 rfl hSepT L
  · refine ⟨L, hL, ?_⟩
    dsimp only
    let TT := TopCat.of (ComplexPoint T)
    let P : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      rationalAlgebraicLineBundleFirstChernClass T hSepT L
    let c := rationalToComplexCohomology TT 2 P
    change (HodgeAtoms.singularCohomologyCupPower TT c).1 (0 + 1) ≠ 0
    rw [cupPower_one_eq c]
    exact c1_ne_zero_of_curve_ample T hSepT L hL
  · refine ⟨L, hL, ?_⟩
    dsimp only
    exact cupPower_ne_zero_of_dim_ge_two T (d' + 2) (by omega) hSepT L hL

/-- For some ample line bundle on a smooth projective complex variety of dimension `d`, the
pairing of the `d`-fold complexified first Chern cup power with the fundamental cycle class is
nonzero. -/
theorem exists_ample_topChern_pairing_ne_zero
    (T : Over (Spec (.of ℂ))) (d : ℕ)
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [Smooth T.hom] [SmoothOfRelativeDimension d T.hom] [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    (hSepT : T.left.IsSeparated)
    (θ : (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * d))
    (hspan : ∀ γ : (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d),
      γ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) (2 * d) γ
        (projectiveCycleClass T (d : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))) • θ) :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf T.left,
      HodgeAtoms.IsAmple T.left L ∧
        let TT := TopCat.of (ComplexPoint T)
        let h : TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
          rationalToComplexCohomology TT 2
            (show TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 from
              rationalAlgebraicLineBundleFirstChernClass T hSepT L)
        mixedKroneckerPairing ℂ TT (2 * d)
          ((HodgeAtoms.singularCohomologyCupPower TT h).1 d)
          (projectiveCycleClass T (d : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
              (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))) ≠ 0 := by
  obtain ⟨L, hL, hpowne⟩ := exists_ample_cupPower_ne_zero T d hSepT
  refine ⟨L, hL, ?_⟩
  let TT := TopCat.of (ComplexPoint T)
  let P : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass T hSepT L
  let h := rationalToComplexCohomology TT 2 P
  let tFund : TensorProduct ℤ ℚ
      (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left (d : ℤ)) :=
    (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
      (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))
  change mixedKroneckerPairing ℂ TT (2 * d)
    ((HodgeAtoms.singularCohomologyCupPower TT h).1 d)
    (projectiveCycleClass T (d : ℤ) tFund) ≠ 0
  intro hN0
  apply hpowne
  have hs := hspan ((HodgeAtoms.singularCohomologyCupPower TT h).1 d)
  rw [hN0, zero_smul] at hs
  exact hs

end HodgeAtoms.Stack
