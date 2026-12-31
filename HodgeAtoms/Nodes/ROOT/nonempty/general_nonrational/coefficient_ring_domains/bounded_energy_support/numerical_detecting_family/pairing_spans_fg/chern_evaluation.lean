module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.kronecker_ulift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

/-- On a complex line bundle, TauCeti's first Chern class is the Euler class of the
reindexed complex orientation. -/
theorem firstChern_eq_eulerClass (B : Type) [TopologicalSpace B] (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] :
    TauCeti.firstChernClass ℂ E =
      ((TauCeti.VectorBundleOrientation.complex ℂ E).reindex
        (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))).eulerClass
          Complex.finrank_real_complex := by
  rw [TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ),
    TauCeti.lineFirstChernClass_def, TauCeti.complexEulerClass_def]

/-- Abstract evaluation: on a compact complex manifold, the TauCeti first Chern class
evaluates against a homology class as minus the integral Chern class evaluation. -/
theorem tauChern_eval_abstract (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Fin 1 → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω M] (E : M → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin 1 → ℂ)]
    (fund : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :
    (((TopCat.of M).singularKronecker ℤ 2 (TauCeti.firstChernClass ℂ E)).hom fund).down =
      -(((TopCat.of M).singularKronecker ℤ 2
        ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of M) 2).hom
          (HodgeAtoms.integralFirstChernClass 1 M E))).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) 2).hom fund)) := by
  have hτ := firstChern_eq_eulerClass M E
  have h1 := HodgeAtoms.complexLineBundleC1_eq_neg_tauCetiEuler 1 M E
  dsimp only at h1
  have htransport :
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℤ (TopCat.of M)).1).hom
          (TauCeti.firstChernClass ℂ E) =
        -((HodgeAtoms.cochainModelComparison ℤ (TopCat.of M) 2).hom
          (HodgeAtoms.integralFirstChernClass 1 M E)) := by
    rw [hτ, h1, neg_neg]
  have hlast := HodgeAtoms.singularKronecker_ulift (TopCat.of M) 2
    (TauCeti.firstChernClass ℂ E) fund
  rw [htransport] at hlast
  have hlin : (((TopCat.of M).singularKronecker ℤ 2
        (-((HodgeAtoms.cochainModelComparison ℤ (TopCat.of M) 2).hom
          (HodgeAtoms.integralFirstChernClass 1 M E)))).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) 2).hom fund)) =
      -(((TopCat.of M).singularKronecker ℤ 2
        ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of M) 2).hom
          (HodgeAtoms.integralFirstChernClass 1 M E))).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) 2).hom fund)) := by
    have h1n : ((TopCat.of M).singularKronecker ℤ 2)
        (-((HodgeAtoms.cochainModelComparison ℤ (TopCat.of M) 2).hom
          (HodgeAtoms.integralFirstChernClass 1 M E))) =
      -(((TopCat.of M).singularKronecker ℤ 2)
        ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of M) 2).hom
          (HodgeAtoms.integralFirstChernClass 1 M E))) := map_neg _ _
    rw [h1n]
    exact LinearMap.neg_apply _ _
  rw [hlin] at hlast
  exact hlast.symm

/-- The TauCeti first Chern class, pulled back to a smooth projective curve, evaluates on the
transported fundamental class to the Euler degree. -/
theorem tauChern_eval (D : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 D.hom]
    [IsProjective D.hom] [ConnectedSpace D.left]
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf D.left) :
    (((TopCat.of (ComplexPoint D)).singularKronecker ℤ 2
      (TauCeti.firstChernClass ℂ (HodgeAtoms.generalAnalyticLineBundle D M).Fiber)).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint D)) 2).inv
          (-(Classical.choose (ExistsUnique.exists
            (HodgeAtoms.integral_complex_fundamental_class 1 D)))))).down =
      M.eulerDegree ℂ := by
  classical
  haveI : SecondCountableTopology (ComplexPoint D) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable D
  haveI : VectorBundle ℝ ℂ (HodgeAtoms.generalAnalyticLineBundle D M).Fiber :=
    VectorBundleCore.vectorBundleRestrictScalars ℝ (HodgeAtoms.generalAnalyticLineBundle D M)
  haveI : (HodgeAtoms.generalAnalyticLineBundle D M).IsContMDiff
      (modelWithCornersSelf ℂ (Fin 1 → ℂ)) ω :=
    (HodgeAtoms.algebraicLineBundleCore_isHolomorphic D M).1 1
  set c := Classical.choose (ExistsUnique.exists
    (HodgeAtoms.integral_complex_fundamental_class 1 D)) with hc
  set fundD := (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint D)) 2).inv (-c) with hfund
  have hnorm := HodgeAtoms.normalizedCurveDegree D M
  dsimp only at hnorm
  have habs := tauChern_eval_abstract (ComplexPoint D)
    (HodgeAtoms.generalAnalyticLineBundle D M).Fiber fundD
  have hfund' : (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint D)) 2).hom fundD = -c := by
    have h2 := CategoryTheory.ConcreteCategory.congr_hom
      (Iso.inv_hom_id (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint D)) 2)) (-c)
    rw [hfund]
    exact h2
  rw [hfund'] at habs
  have h2 := HodgeAtoms.algebraicLineBundleFirstChernClass_eq_integralFirstChernClass D 1 M
  dsimp only at h2
  rw [← h2] at habs
  have hneg : (((TopCat.of (ComplexPoint D)).singularKronecker ℤ 2
        ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint D)) 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass D 1 M))).hom (-c)) =
      -(((TopCat.of (ComplexPoint D)).singularKronecker ℤ 2
        ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint D)) 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass D 1 M))).hom c) := map_neg _ _
  rw [hneg, neg_neg, hnorm] at habs
  exact habs

/-- Naturality of the TauCeti first Chern class of an analytic line bundle under pullback
along a morphism of complex schemes. -/
theorem tauChern_pullback (Y D : Over (Spec ↧ℂ)) (f : D ⟶ Y)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    TauCeti.firstChernClass ℂ
        (HodgeAtoms.generalAnalyticLineBundle D
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber =
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) 2)
        (TauCeti.firstChernClass ℂ (HodgeAtoms.generalAnalyticLineBundle Y L).Fiber) := by
  obtain ⟨e_fiber, Φ, hΦ1, -, -, -⟩ := HodgeAtoms.analytic_pullback_bundle_iso D Y f L
  have hcont : Continuous (fun v : Bundle.TotalSpace ℂ
        (HodgeAtoms.generalAnalyticLineBundle D
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber =>
      Bundle.TotalSpace.mk' ℂ (Point.continuousMap f v.proj) (e_fiber v.proj v.snd)) := by
    have heq : (fun v : Bundle.TotalSpace ℂ
          (HodgeAtoms.generalAnalyticLineBundle D
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber =>
        Bundle.TotalSpace.mk' ℂ (Point.continuousMap f v.proj) (e_fiber v.proj v.snd)) =
        Bundle.Pullback.lift (Point.continuousMap f) ∘ Φ := by
      funext v
      show Bundle.TotalSpace.mk' ℂ (Point.continuousMap f v.proj) (e_fiber v.proj v.snd) =
        Bundle.Pullback.lift (Point.continuousMap f) (Φ v)
      rw [hΦ1 v]
      exact (Bundle.Pullback.lift_mk (Point.continuousMap f) v.proj
        (e_fiber v.proj v.snd)).symm
    rw [heq]
    exact (Pullback.continuous_lift ℂ _ _).comp Φ.continuous
  exact TauCeti.firstChernClass_eq_singularCohomologyMap_of_fiberwise hcont
