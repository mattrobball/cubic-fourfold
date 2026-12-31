module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.euler_betti_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.coefficient_naturality.gysin_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped DirectSum TensorProduct Classical Manifold ContDiff

namespace HodgeAtoms

/-- For equal relative dimensions, the canonical complex chart structures on the complex
points of a scheme are heterogeneously equal. -/
theorem heq_complexPointChartedSpace_of_dim_eq
    (Y : Over (Spec (CommRingCat.of ℂ))) {d₁ d₂ : ℕ}
    [SmoothOfRelativeDimension d₁ Y.hom] [SmoothOfRelativeDimension d₂ Y.hom]
    [T2Space (ComplexPoint Y)] [CompactSpace (ComplexPoint Y)]
    (h : d₁ = d₂) :
    HEq (inferInstance : ChartedSpace (Fin d₁ → ℂ) (ComplexPoint Y))
      (inferInstance : ChartedSpace (Fin d₂ → ℂ) (ComplexPoint Y)) := by
  subst h
  exact HEq.rfl

/-- For equal relative dimensions, the real chart structure chosen by
`complexChartTauOrientation` is heterogeneously equal. -/
theorem heq_complexChartTauOrientation_choose_of_dim_eq
    (Y : Over (Spec (CommRingCat.of ℂ))) {d₁ d₂ : ℕ}
    [SmoothOfRelativeDimension d₁ Y.hom] [SmoothOfRelativeDimension d₂ Y.hom]
    [T2Space (ComplexPoint Y)] [CompactSpace (ComplexPoint Y)]
    (h : d₁ = d₂) :
    HEq (complexChartTauOrientation d₁ (ComplexPoint Y)).choose
      (complexChartTauOrientation d₂ (ComplexPoint Y)).choose := by
  subst h
  exact HEq.rfl

/-- For equal relative dimensions, the orientation chosen by `complexChartTauOrientation`
is heterogeneously equal. -/
theorem heq_complexChartTauOrientation_orientation_of_dim_eq
    (Y : Over (Spec (CommRingCat.of ℂ))) {d₁ d₂ : ℕ}
    [SmoothOfRelativeDimension d₁ Y.hom] [SmoothOfRelativeDimension d₂ Y.hom]
    [T2Space (ComplexPoint Y)] [CompactSpace (ComplexPoint Y)]
    (h : d₁ = d₂) :
    HEq (complexChartTauOrientation d₁ (ComplexPoint Y)).choose_spec.choose
      (complexChartTauOrientation d₂ (ComplexPoint Y)).choose_spec.choose := by
  subst h
  exact HEq.rfl

/-- The Betti oriented Gysin pushforward is unchanged when source and target chart
dimensions are replaced by equal ones with heterogeneously equal chart structures and
orientations. -/
theorem bettiOrientedGysinPushforward_cast_dim
    (K : Type) [CommRing K]
    {D B : Type} [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [TopologicalSpace B] [T2Space B] [CompactSpace B]
    {nD₁ nD₂ j₁ j₂ : ℕ}
    [instD₁ : ChartedSpace (Fin nD₁ → ℝ) D] [instD₂ : ChartedSpace (Fin nD₂ → ℝ) D]
    [instB₁ : ChartedSpace (Fin (2 * j₁) → ℝ) B] [instB₂ : ChartedSpace (Fin (2 * j₂) → ℝ) B]
    (oD₁ : TauCeti.HomologicalOrientation D (Fin nD₁ → ℝ) nD₁)
    (oD₂ : TauCeti.HomologicalOrientation D (Fin nD₂ → ℝ) nD₂)
    (oB₁ : TauCeti.HomologicalOrientation B (Fin (2 * j₁) → ℝ) (2 * j₁))
    (oB₂ : TauCeti.HomologicalOrientation B (Fin (2 * j₂) → ℝ) (2 * j₂))
    (hD : nD₁ = nD₂) (hB : j₁ = j₂)
    (hinD : HEq instD₁ instD₂) (hoD : HEq oD₁ oD₂)
    (hinB : HEq instB₁ instB₂) (hoB : HEq oB₁ oB₂)
    (j : TopCat.of D ⟶ TopCat.of B) {m t : ℕ}
    (h₁ : m + 2 * j₁ = t + nD₁) (h₂ : m + 2 * j₂ = t + nD₂)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m) :
    bettiOrientedGysinPushforward K nD₁ (2 * j₁) D B oD₁ oB₁ j m t h₁ α =
      bettiOrientedGysinPushforward K nD₂ (2 * j₂) D B oD₂ oB₂ j m t h₂ α := by
  subst hD
  subst hB
  obtain rfl := eq_of_heq hinD
  obtain rfl := eq_of_heq hoD
  obtain rfl := eq_of_heq hinB
  obtain rfl := eq_of_heq hoB
  rfl

/-- The chosen comparison of `betti_hc_cochain_comparison` is the canonical
`bettiHcCochainIso`. -/
theorem chosen_betti_hc_cochain_comparison_eq
    (K : Type) [Field K] (T : TopCat.{0}) :
    Classical.choose (betti_hc_cochain_comparison K) T = bettiHcCochainIso K T := by
  apply betti_hc_cochain_comparison_unique K T
  intro j φ
  exact (Classical.choose_spec (betti_hc_cochain_comparison K)).1 T j φ

/-- The `compD` isomorphism in `blowupDecompositionExceptional_eq` is the inverse of
`cochainModelComparison`. -/
theorem compD_eq_cochainModelComparison_symm
    (K : Type) [Field K] (T : TopCat.{0}) (n : ℕ) :
    (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) n).mapIso
        (Classical.choose (betti_hc_cochain_comparison K) T) =
      (cochainModelComparison K T n).symm := by
  rw [chosen_betti_hc_cochain_comparison_eq, cochainModelComparison_eq_homologyMapIso]
  rfl

/-- The cochain-model comparison commutes with integral-to-rational coefficient change. -/
theorem cochainModelComparison_integralToRationalCohomology
    (T : TopCat.{0}) (n : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℤ T n) :
    (cochainModelComparison ℚ T n).hom (integralToRationalCohomology T n a) =
      (integralCoefficientMap T n).hom ((cochainModelComparison ℤ T n).hom a) := by
  rw [integralToRationalCohomology_apply]
  have h : (cochainModelComparison ℚ T n).hom
      ((cochainModelComparison ℚ T n).inv.hom
        ((integralCoefficientMap T n).hom ((cochainModelComparison ℤ T n).hom a))) =
      (integralCoefficientMap T n).hom ((cochainModelComparison ℤ T n).hom a) := by
    exact CategoryTheory.Iso.inv_hom_id_apply (cochainModelComparison ℚ T n) _
  exact h

/-- The rational-to-complex comparison after the cochain-model comparison sends a
rationalized integral class to its complex integral class. -/
theorem rationalToComplexCohomology_cochainModelComparison_integralToRational
    (T : TopCat.{0}) (a : AlgebraicTopology.Singular.Cohomology ℤ T 2) :
    rationalToComplexCohomology T 2
        ((cochainModelComparison ℚ T 2).hom (integralToRationalCohomology T 2 a)) =
      complexIntegralClass T 2 a := by
  rw [integralToRationalCohomology_apply]
  change rationalToComplexCohomology T 2
      (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ T 2).hom
        (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ T 2).inv
          ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom a)))) =
      complexIntegralClass T 2 a
  have hcancel := CategoryTheory.Iso.inv_hom_id_apply (cochainModelComparison ℚ T 2)
    ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom a))
  calc rationalToComplexCohomology T 2
        (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ T 2).hom
          (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ T 2).inv
            ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom a)))) =
      rationalToComplexCohomology T 2
        ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom a)) :=
      congrArg _ hcancel
    _ = complexIntegralClass T 2 a := rfl

/-- The rational-to-complex comparison commutes with cup powers. -/
theorem rationalToComplexCohomology_singularCohomologyCupPower
    (T : TopCat.{0})
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) (l : ℕ) :
    rationalToComplexCohomology T (2 * l)
        ((singularCohomologyCupPower T x).val l) =
      (singularCohomologyCupPower T (rationalToComplexCohomology T 2 x)).val l := by
  have hcup : ∀ (p q : ℕ)
      (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (b : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      rationalToComplexCohomology T (p + q)
          (T.singularCup ℚ (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b) =
        T.singularCup ℂ (λ_ _).inv (λ_ _).hom p q (p + q) rfl
          (rationalToComplexCohomology T p a)
          (rationalToComplexCohomology T q b) := by
    intro p q a b
    have h := (rationalToComplex_pullback_cup_unit (𝟙 T)).2.1 p q a b
    simp only [rationalToComplexCohomology_apply]
    change @Eq (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q)) _ _ at h
    exact h
  induction l with
  | zero =>
      rw [(singularCohomologyCupPower T x).2.1,
        (singularCohomologyCupPower T (rationalToComplexCohomology T 2 x)).2.1]
      have h := (rationalToComplex_pullback_cup_unit (𝟙 T)).2.2
      simp only [rationalToComplexCohomology_apply]
      change @Eq (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * 0)) _ _ at h
      exact h
  | succ l ih =>
      rw [(singularCohomologyCupPower T x).2.2.1 l,
        (singularCohomologyCupPower T (rationalToComplexCohomology T 2 x)).2.2.1 l]
      have h := hcup (2 * l) 2
        ((singularCohomologyCupPower T x).val l) x
      rw [ih] at h
      exact h

/-- The degreewise comparison from rational HodgeConjecture cohomology to complex Tau Ceti
cohomology. -/
noncomputable def rationalToComplexComparison (T : TopCat.{0}) (n : ℕ) :
    AlgebraicTopology.Singular.Cohomology ℚ T n →+
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n :=
  (rationalToComplexCohomology T n).comp
    ((cochainModelComparison ℚ T n).hom.hom).toAddMonoidHom

/-- Evaluation of `rationalToComplexComparison`. -/
theorem rationalToComplexComparison_apply (T : TopCat.{0}) (n : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℚ T n) :
    rationalToComplexComparison T n a =
      rationalToComplexCohomology T n ((cochainModelComparison ℚ T n).hom a) := by
  simp [rationalToComplexComparison]

end HodgeAtoms
