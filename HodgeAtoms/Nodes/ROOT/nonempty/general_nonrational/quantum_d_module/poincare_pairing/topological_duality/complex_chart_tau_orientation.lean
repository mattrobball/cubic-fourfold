module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_integral_projection
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class
import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The complex chart generators normalize a Tau Ceti orientation on the underlying
real manifold, including in complex dimension zero. -/
@[blueprint "complex_chart_tau_orientation"]
theorem complexChartTauOrientation (N : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin N → ℂ) M] [IsManifold 𝓘(ℂ, Fin N → ℂ) ω M] :
    ∃ hRealCharts : ChartedSpace (Fin (2 * N) → ℝ) M,
    ∃ o : TauCeti.HomologicalOrientation M (Fin (2 * N) → ℝ) (2 * N),
      letI := hRealCharts
      ∀ (y : M) (φ : OpenPartialHomeomorph M (Fin N → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω M →
        ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * N)).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * N)).hom
              (o.fundamentalClass (Module.finrank_fin_fun ℝ))) =
            chartLocalClass N φ y hy := by
  classical
  have hfin : Module.finrank ℝ (Fin N → ℂ) = Module.finrank ℝ (Fin (2 * N) → ℝ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_fin_fun]
    simp [Complex.finrank_real_complex, mul_comm]
  let e : (Fin N → ℂ) ≃L[ℝ] (Fin (2 * N) → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfin
  let hC : ChartedSpace (Fin (2 * N) → ℝ) (Fin N → ℂ) :=
    e.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let hR : ChartedSpace (Fin (2 * N) → ℝ) M := ChartedSpace.comp _ (Fin N → ℂ) M
  obtain ⟨c, hc⟩ : ∃ c : Homology ℤ (TopCat.of M) (2 * N), ∀ x : M,
      (relativeHomologyProjection ℤ (pointComplementPair x) (2 * N)).hom c =
        chartLocalClass N (chartAt (Fin N → ℂ) x) x (mem_chart_source _ x) := by
    -- Hatcher 3.27(a) with `A = M`, through the comparison with Tau Ceti's relative homology.
    let S := ModuleCat.of ℤ ℤ
    let b := fun Q : TopPair.{0} => relativeHomologyTauCetiIso ℤ Q (2 * N)
    have hn : Module.finrank ℝ (Fin N → ℂ) = 2 * N := hfin.trans (Module.finrank_fin_fun ℝ)
    have hTC : ∀ {A B : Set M} (hAB : A ⊆ B),
        TauCeti.localHomologyRestriction S hAB (2 * N) =
          TopPair.singularHomologyMap (supportInclusionPairMap (TopCat.of M) hAB) S (2 * N) := by
      intro A B hAB
      rw [TauCeti.localHomologyRestriction_def]
      congr 1
      apply MorphismProperty.Arrow.Hom.ext
      · ext t; exact Subtype.ext (TopPair.ofSubsetMap_snd_apply (𝟙 (TopCat.of M)) _ t)
      · ext t; exact TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of M)) _ t
    have hnat : ∀ {Q Q' : TopPair.{0}} (f : Q ⟶ Q') (z : RelativeHomology ℤ Q (2 * N)),
        (b Q').hom (relativeHomologyMap ℤ (2 * N) f z) =
          TopPair.singularHomologyMap f S (2 * N) ((b Q).hom z) := fun f z =>
      ConcreteCategory.congr_hom (relativeHomologyTauCetiIso_naturality ℤ f (2 * N)) z
    obtain ⟨g, hg, -⟩ := TauCeti.existsUnique_localHomologyRestriction_eq_of_isCompact
      (E := Fin N → ℂ) S (n := 2 * N) hn (isCompact_univ (X := M))
      (fun x => (b _).hom (chartLocalClass N (chartAt (Fin N → ℂ) x) x (mem_chart_source _ x)))
      (fun x _ => by
        obtain ⟨W, hW, hxW, ν, hν⟩ := chartLocalClass_locally_consistent N x
        refine ⟨W, by rw [nhdsWithin_univ]; exact hW.mem_nhds hxW, (b _).hom ν, fun y hy _ => ?_⟩
        rw [← hν y hy, hTC]
        exact (hnat _ ν).symm)
    obtain ⟨c, hcg⟩ :=
      (TauCeti.singularHomologyπ_compl_univ_bijective (M := M) S (2 * N)).surjective g
    refine ⟨c, fun x => (b (pointComplementPair x)).toLinearEquiv.injective ?_⟩
    change (b _).hom _ = (b _).hom _
    have hproj := ConcreteCategory.congr_hom
      (relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℤ (pointComplementPair x)
        (2 * N)) c
    refine hproj.trans ?_
    refine (TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ S x c).symm.trans ?_
    refine (TauCeti.singularHomologyToLocalHomology_apply S x c).trans ?_
    exact (congrArg _ hcg).trans (hg x (Set.mem_univ x))
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let a : (TopCat.toSSet.obj (TopCat.of M)).homology R (2 * N) ≅
      Homology ℤ (TopCat.of M) (2 * N) := TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * N)
  let γ := a.inv c
  let loc := fun x : M => TauCeti.singularHomologyToLocalHomology R x (2 * N) γ
  have hloc (x : M) : (relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * N)).hom
      (loc x) = chartLocalClass N (chartAt (Fin N → ℂ) x) x (mem_chart_source _ x) := by
    have hnew : a.hom ≫ relativeHomologyProjection ℤ (pointComplementPair x) (2 * N) =
        (pointComplementPair x).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * N) ≫
          (relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * N)).hom := by
      rw [show a = TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * N) from rfl]
      exact proper_degree_integral_projection (pointComplementPair x) (2 * N)
    have h := ConcreteCategory.congr_hom hnew γ
    have ht : loc x = ((pointComplementPair x).singularHomologyπ R (2 * N)).hom γ :=
      TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ R x γ
    rw [ht, ← hc x]
    refine h.symm.trans ?_
    exact congrArg _ (a.inv_hom_id_apply c)
  have hgen (x : M) : TauCeti.IsLocalOrientation x (2 * N) (loc x) := by
    rw [TauCeti.isLocalOrientation_iff]
    intro z
    let iso := relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * N)
    obtain ⟨m, hm⟩ := (chartLocalClass_zsmul_bijective N (chartAt (Fin N → ℂ) x) x
      (mem_chart_source _ x)).surjective (iso.hom z)
    refine ⟨m, iso.toLinearEquiv.injective ?_⟩
    change iso.hom (m • loc x) = iso.hom z
    rw [map_zsmul, hloc]
    exact hm
  let O : TauCeti.HomologicalOrientation M (Fin (2 * N) → ℝ) (2 * N) :=
    { toFun := fun x => ⟨loc x, hgen x⟩
      localOrientationTransport_toFun' := fun {x y} f => by
        apply Subtype.ext
        rw [TauCeti.coe_localOrientationTransport]
        simpa only [loc, TauCeti.singularHomologyToLocalHomology_apply,
          ← ConcreteCategory.comp_apply] using
          ConcreteCategory.congr_hom
            (TauCeti.localHomologyRestriction_univ_comp_localHomologyTransport
              (M := M) (E := Fin (2 * N) → ℝ) R (2 * N) f)
            (((TopPair.ofSubset ((Set.univ : Set (TopCat.of M))ᶜ)).singularHomologyπ R
              (2 * N)).hom γ) }
  have hγ : γ = O.fundamentalClass (Module.finrank_fin_fun ℝ) :=
    O.eq_fundamentalClass (Module.finrank_fin_fun ℝ) (fun _ => rfl)
  refine ⟨hR, O, fun y φ hφ hy => ?_⟩
  rw [← hγ]
  change (relativeHomologyProjection ℤ (pointComplementPair y) (2 * N)).hom (a.hom (a.inv c)) = _
  rw [a.inv_hom_id_apply c, hc y]
  exact chartLocalClass_eq N _ φ (IsManifold.chart_mem_maximalAtlas y) hφ y
    (mem_chart_source _ y) hy

/-- The sealed real chart structure of a compact complex manifold: the chosen chart
structure of `complexChartTauOrientation`, packaged once here so that other files use
this def instead of choosing from the existence theorem. -/
@[no_expose] noncomputable def complexChartRealCharts (N : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin N → ℂ) M] [IsManifold 𝓘(ℂ, Fin N → ℂ) ω M] :
    ChartedSpace (Fin (2 * N) → ℝ) M :=
  (complexChartTauOrientation N M).choose

/-- The sealed Tau Ceti homological orientation of a compact complex manifold, for the
sealed real chart structure `complexChartRealCharts`. -/
@[no_expose] noncomputable def complexChartTauOrientationData (N : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin N → ℂ) M] [IsManifold 𝓘(ℂ, Fin N → ℂ) ω M] :
    letI := complexChartRealCharts N M
    TauCeti.HomologicalOrientation M (Fin (2 * N) → ℝ) (2 * N) :=
  (complexChartTauOrientation N M).choose_spec.choose

/-- The sealed orientation's fundamental class restricts at every point to the chart
local class, for the sealed real chart structure, as in
`complexChartTauOrientation`. -/
theorem complexChartTauOrientationData_spec (N : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin N → ℂ) M] [IsManifold 𝓘(ℂ, Fin N → ℂ) ω M] :
    letI := complexChartRealCharts N M
    ∀ (y : M) (φ : OpenPartialHomeomorph M (Fin N → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω M →
      ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * N)).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * N)).hom
            ((complexChartTauOrientationData N M).fundamentalClass
              (Module.finrank_fin_fun ℝ))) =
          chartLocalClass N φ y hy :=
  (complexChartTauOrientation N M).choose_spec.choose_spec

/-- Compatibility of the sealed real charts with the original orientation witness. -/
theorem complexChartRealCharts_eq_choose (N : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin N → ℂ) M] [IsManifold 𝓘(ℂ, Fin N → ℂ) ω M] :
    complexChartRealCharts N M = (complexChartTauOrientation N M).choose := by
  rfl

/-- Compatibility of the sealed orientation with the original orientation witness. -/
theorem complexChartTauOrientationData_heq_choose (N : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin N → ℂ) M] [IsManifold 𝓘(ℂ, Fin N → ℂ) ω M] :
    HEq (complexChartTauOrientationData N M)
      ((complexChartTauOrientation N M).choose_spec.choose) := by
  rfl

end HodgeAtoms
