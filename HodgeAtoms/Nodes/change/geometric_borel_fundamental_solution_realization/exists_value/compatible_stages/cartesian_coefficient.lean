module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.stage_push
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.base_class
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.single_cycle.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.complex_dual_class
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.cycle_dimension.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild2
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.master_borel_pushforward_lambda.cap_base_change
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.master_borel_pushforward_lambda.projective_restriction

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular MonoidalCategory
open scoped ENat

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "BS(" s ")" => borelApproximation PUnit s

/-- Cartesian comparison for stages of different groups, with a homology-injective
base map and insertions compatible along the map of evaluation targets. -/
theorem finiteBorelDescendantCoefficient_restrict_of_cartesian_map
    {D : Type*} [Zero D] (d : D)
    {Y Y' B₀ B₁ : TopCat.{0}}
    {s t n : ℕ} (hst : s ≤ t)
    (A : FiniteBorelDescendantStage PUnit.{1} n s (2 * s) Y B₀)
    (A' : FiniteBorelDescendantStage PUnit.{1} n t (2 * t) Y' B₁)
    (B B' : Over S)
    [AlgebraicGeometry.IsIntegral B.left] [IsLocallyNoetherian B.left] [IsProjective B.hom]
    [LocallyOfFiniteType (B.left ↘ S)] [SmoothOfRelativeDimension s B.hom]
    [AlgebraicGeometry.IsIntegral B'.left] [IsLocallyNoetherian B'.left] [IsProjective B'.hom]
    [LocallyOfFiniteType (B'.left ↘ S)] [SmoothOfRelativeDimension t B'.hom]
    (j : B ⟶ B') [IsClosedImmersion j.left] (f : A.P ⟶ A'.P) (p : A.P ⟶ B) (p' : A'.P ⟶ B')
    (sq : IsPullback f p p' j) (e m m' : ℕ) [SmoothOfRelativeDimension e p'.left]
    [SmoothOfRelativeDimension m A.P.hom] [SmoothOfRelativeDimension m' A'.P.hom]
    (hm : s + e = m) (hm' : t + e = m')
    (E : ComplexPoint B ≃ₜ B₀) (E' : ComplexPoint B' ≃ₜ B₁)
    (i : B₀ ⟶ B₁) (hinj : ∀ l, Function.Injective (homologyMap ℂ l i))
    (hj : ∀ y, E' (Point.map j y) = i (E y))
    (hp : A.p = TopCat.ofHom (Point.continuousMap p) ≫ TopCat.ofHom ⟨E, E.continuous⟩)
    (hp' : A'.p = TopCat.ofHom (Point.continuousMap p') ≫ TopCat.ofHom ⟨E', E'.continuous⟩)
    (g : Y ⟶ Y') (hsq : ∀ i, TopCat.ofHom (Point.continuousMap f) ≫ A'.pr i =
      A.pr i ≫ g)
    (k : Fin n → ℕ) (hv : A.v PUnit.unit = A'.v PUnit.unit)
    (hk : (∑ i, (k i : ℤ)) ≤ A.v PUnit.unit + s) :
    letI := A.hausdorff
    letI := A.charts
    letI := A.compact
    letI := A'.hausdorff
    letI := A'.charts
    letI := A'.compact
    letI := A.integral
    letI := A'.integral
    letI := A.projective
    letI := A'.projective
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (tensorLeft (𝟙_ (ModuleCat ℚ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (leftUnitorNatIso (ModuleCat ℚ)).symm
    homologyMap ℂ (2 * s) (TopCat.ofHom ⟨E, E.continuous⟩) (qToCHomology _ _ (rationalFundamentalClass s B)) =
      coefficientFundamentalClass ℂ (2 * s) B₀ A.orientation →
    homologyMap ℂ (2 * t) (TopCat.ofHom ⟨E', E'.continuous⟩) (qToCHomology _ _ (rationalFundamentalClass t B')) =
      coefficientFundamentalClass ℂ (2 * t) B₁ A'.orientation →
    (∀ (c r r' : ℕ) (h : 2 * c + 2 * r = 2 * m) (h' : 2 * c + 2 * r' = 2 * m')
      (hr : (stageCappedCycle A PUnit.unit k).1 = (r : ℤ))
      (hr' : (stageCappedCycle A' PUnit.unit k).1 = (r' : ℤ)),
      ∃ u : (TopCat.of (ComplexPoint A'.P)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c),
        stageEvaluationCycle A PUnit.unit k r hr =
          ((TopCat.of (ComplexPoint A.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r) (2 * m) h
            ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) (2 * c)).hom u)).hom
            (rationalFundamentalClass m A.P) ∧
        stageEvaluationCycle A' PUnit.unit k r' hr' =
          ((TopCat.of (ComplexPoint A'.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r') (2 * m') h' u).hom
            (rationalFundamentalClass m' A'.P)) →
    ∀ (x : Fin n → OrdinaryCohomologyRing Y' ℂ) (y : Fin n → OrdinaryCohomologyRing Y ℂ)
      (_ : ∀ j, ordinaryCohomologyPullback ℂ g.hom (x j) = y j) (q : ℕ),
      cohomologyMap ℂ q i
        (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d)
          (fun _ => True) (by intro z; simp) (A'.reindex Subtype.val) x k q) =
        finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d)
          (fun _ => True) (by intro z; simp) (A.reindex Subtype.val)
          y k q := by
  intro ho ho' dual x y hy q
  by_cases hs : d = 0 ∧ n < 3
  · rw [finiteBorelDescendantCoefficient_eq_zero_of_unstable _ _ _ _ _ _ _ _ hs,
      finiteBorelDescendantCoefficient_eq_zero_of_unstable _ _ _ _ _ _ _ _ hs,
      DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  let r := (A.v PUnit.unit + s - ∑ i, (k i : ℤ)).toNat
  let r' := (A'.v PUnit.unit + t - ∑ i, (k i : ℤ)).toNat
  have hr : (stageCappedCycle A PUnit.unit k).1 = (r : ℤ) := by
    rw [stageCappedCycle_dimension]; unfold r; omega
  have hr' : (stageCappedCycle A' PUnit.unit k).1 = (r' : ℤ) := by
    rw [stageCappedCycle_dimension]; unfold r'; omega
  have hdim : r + t = r' + s := by unfold r r'; omega
  rw [finiteBorelDescendantCoefficient_eq_stageEvaluationCycle d hs A' x k r' hr',
    finiteBorelDescendantCoefficient_eq_stageEvaluationCycle d hs A _ k r hr]
  let F := TopCat.ofHom (Point.continuousMap f)
  have hc : F ≫ A'.p = A.p ≫ i := by
    rw [hp, hp']
    ext y
    change E' (Point.map p' (Point.map f y)) = i (E (Point.map p y))
    rw [← Point.map_comp_apply, sq.w, Point.map_comp_apply]
    exact hj _
  refine stageEvaluationCycle_restrict_of_classes_map A A' _ _ k r r' hr hr' F i
    hinj hc g hsq x y hy q ?_
  let := A.integral
  let := A'.integral
  let := A.projective
  let := A'.projective
  let := A.noetherian
  let := A'.noetherian
  let := A.finiteType
  let := A'.finiteType
  by_cases hle : r ≤ m
  · have h : 2 * (m - r) + 2 * r = 2 * m := by omega
    have h' : 2 * (m - r) + 2 * r' = 2 * m' := by omega
    obtain ⟨u, hu, hu'⟩ := dual _ _ _ h h' hr hr'
    have hb : 2 * (t - s) + 2 * s = 2 * t := by omega
    have hd : 2 * (t - s) + 2 * m = 2 * m' := by omega
    obtain ⟨w, hw, hw'⟩ := exists_dualClass_of_isPullback B B' A.P A'.P s t e m m' (t - s)
      j f p p' sq hm hm' hb hd
    let := A.hausdorff
    let := A.charts
    let := A.compact
    let := A'.hausdorff
    let := A'.charts
    let := A'.compact
    obtain ⟨W, hW, hW'⟩ := exists_complex_dualClass_of_rational B B' A.P A'.P s t m m' (t - s)
      A.orientation A'.orientation E E' j f p' i hj _ _ _ _ ho ho' hb hd w hw hw'
    refine Or.inr ⟨m, m', t - s, hd, hb, _, _, W, m - r, h, h', u, hW, ?_, hu, hu'⟩
    rw [hp']
    exact hW'
  · refine Or.inl ⟨stageEvaluationCycle_zero_of_dimension _ _ _ _ _ ?_,
      stageEvaluationCycle_zero_of_dimension _ _ _ _ _ ?_⟩
    · rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension A.P m]
      exact_mod_cast (show m < r by omega)
    · rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension A'.P m']
      exact_mod_cast (show m' < r' by omega)

/-- Comparison of singleton coefficients over a Cartesian square of evaluation
powers. Only cycles in the actual dimension range require a duality argument. -/
theorem finiteBorelDescendantCoefficient_restrict_of_cartesian
    {D : Type*} [Zero D] (d : D)
    {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    {s t n : ℕ} (hst : s ≤ t)
    (A : FiniteBorelDescendantStage PUnit.{1} n s (2 * s) (borelApproximation Z s) (BS(s)))
    (A' : FiniteBorelDescendantStage PUnit.{1} n t (2 * t) (borelApproximation Z t) (BS(t)))
    (B B' : Over S)
    [AlgebraicGeometry.IsIntegral B.left] [IsLocallyNoetherian B.left] [IsProjective B.hom]
    [LocallyOfFiniteType (B.left ↘ S)] [SmoothOfRelativeDimension s B.hom]
    [AlgebraicGeometry.IsIntegral B'.left] [IsLocallyNoetherian B'.left] [IsProjective B'.hom]
    [LocallyOfFiniteType (B'.left ↘ S)] [SmoothOfRelativeDimension t B'.hom]
    (j : B ⟶ B') [IsClosedImmersion j.left] (f : A.P ⟶ A'.P) (p : A.P ⟶ B) (p' : A'.P ⟶ B')
    (sq : IsPullback f p p' j) (e m m' : ℕ) [SmoothOfRelativeDimension e p'.left]
    [SmoothOfRelativeDimension m A.P.hom] [SmoothOfRelativeDimension m' A'.P.hom]
    (hm : s + e = m) (hm' : t + e = m')
    (E : ComplexPoint B ≃ₜ BS(s)) (E' : ComplexPoint B' ≃ₜ BS(t))
    (hj : ∀ y, E' (Point.map j y) = finiteModelInclusion PUnit s t hst (E y))
    (hp : A.p = TopCat.ofHom (Point.continuousMap p) ≫ TopCat.ofHom ⟨E, E.continuous⟩)
    (hp' : A'.p = TopCat.ofHom (Point.continuousMap p') ≫ TopCat.ofHom ⟨E', E'.continuous⟩)
    (g : ℂˣ) (hsq : ∀ i, TopCat.ofHom (Point.continuousMap f) ≫ A'.pr i =
      A.pr i ≫ borelApproximationSmul Z s g ≫ finiteModelInclusion Z s t hst)
    (k : Fin n → ℕ) (hv : A.v PUnit.unit = A'.v PUnit.unit)
    (hk : (∑ i, (k i : ℤ)) ≤ A.v PUnit.unit + s) :
    letI := A.hausdorff
    letI := A.charts
    letI := A.compact
    letI := A'.hausdorff
    letI := A'.charts
    letI := A'.compact
    letI := A.integral
    letI := A'.integral
    letI := A.projective
    letI := A'.projective
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (tensorLeft (𝟙_ (ModuleCat ℚ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (leftUnitorNatIso (ModuleCat ℚ)).symm
    homologyMap ℂ (2 * s) (TopCat.ofHom ⟨E, E.continuous⟩) (qToCHomology _ _ (rationalFundamentalClass s B)) =
      coefficientFundamentalClass ℂ (2 * s) (BS(s)) A.orientation →
    homologyMap ℂ (2 * t) (TopCat.ofHom ⟨E', E'.continuous⟩) (qToCHomology _ _ (rationalFundamentalClass t B')) =
      coefficientFundamentalClass ℂ (2 * t) (BS(t)) A'.orientation →
    (∀ (c r r' : ℕ) (h : 2 * c + 2 * r = 2 * m) (h' : 2 * c + 2 * r' = 2 * m')
      (hr : (stageCappedCycle A PUnit.unit k).1 = (r : ℤ))
      (hr' : (stageCappedCycle A' PUnit.unit k).1 = (r' : ℤ)),
      ∃ u : (TopCat.of (ComplexPoint A'.P)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c),
        stageEvaluationCycle A PUnit.unit k r hr =
          ((TopCat.of (ComplexPoint A.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r) (2 * m) h
            ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) (2 * c)).hom u)).hom
            (rationalFundamentalClass m A.P) ∧
        stageEvaluationCycle A' PUnit.unit k r' hr' =
          ((TopCat.of (ComplexPoint A'.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r') (2 * m') h' u).hom
            (rationalFundamentalClass m' A'.P)) →
    ∀ (x : Fin n → OrdinaryCohomologyRing (borelApproximation Z t) ℂ) (q : ℕ),
      cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst)
        (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d)
          (fun _ => True) (by intro z; simp) (A'.reindex Subtype.val) x k q) =
        finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d)
          (fun _ => True) (by intro z; simp) (A.reindex Subtype.val)
          (fun i => ordinaryCohomologyPullback ℂ (finiteModelInclusion Z s t hst).hom (x i)) k q := by
  intro ho ho' dual x q
  exact finiteBorelDescendantCoefficient_restrict_of_cartesian_map d hst A A'
    B B' j f p p' sq e m m' hm hm' E E' (finiteModelInclusion PUnit s t hst)
    (fun l => homologyMap_injective_of_cohomology_surjective _ l
      (finiteModelInclusion_point_cohomology_surjective hst l)) hj hp hp'
    (borelApproximationSmul Z s g ≫ finiteModelInclusion Z s t hst) hsq k hv hk ho ho'
    dual x _ (fun j => by rw [ordinaryCohomologyPullback_comp_stage,
      borelApproximationSmul_ordinaryCohomologyPullback]) q

end HodgeAtoms
