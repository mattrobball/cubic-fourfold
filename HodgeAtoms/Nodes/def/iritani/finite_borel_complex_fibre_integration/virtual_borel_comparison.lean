module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».point_borel_stage
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison_unique
import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear
import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual.api
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance
import TauCeti.Geometry.Manifold.PullbackGroupoid
import HodgeAtoms.Nodes.«def».iritani.borel_finrank_le.stage_y

public noncomputable section
open CategoryTheory AlgebraicTopology.Singular TauCeti MonoidalCategory
open scoped Manifold ContDiff
namespace HodgeAtoms

open TauCeti.ComplexProjectiveSpace in
theorem pointBorelStageComplexManifolds_borelStageComplexOrientation (s : ℕ) :
    letI := EquivariantLoop.pointChartedSpace
    let hP := EquivariantLoop.pointBorelStageComplexManifolds s
    letI := hP.choose
    letI := hP.choose_spec.choose
    letI := hP.choose_spec.choose_spec.choose
    letI := hP.choose_spec.choose_spec.choose_spec.1
    let c := complexChartRealCharts (0 + s) (borelApproximation PUnit.{1} s)
    letI := c
    let o := complexChartTauOrientationData (0 + s) (borelApproximation PUnit.{1} s)
    let hcast := Nat.zero_add s
    letI := Eq.ndrec (motive := fun n => ChartedSpace (Fin (2 * n) → ℝ)
      (borelApproximation PUnit.{1} s)) c hcast
    BorelStageComplexOrientation s
      (Eq.rec (motive := fun n h => @HomologicalOrientation (borelApproximation PUnit.{1} s)
        (Fin (2 * n) → ℝ) _ _ _ _ _ (Eq.ndrec (motive := fun j =>
          ChartedSpace (Fin (2 * j) → ℝ) (borelApproximation PUnit.{1} s)) c h) (2 * n)) o hcast) := by
  let := EquivariantLoop.pointChartedSpace
  let hP := EquivariantLoop.pointBorelStageComplexManifolds s
  let := hP.choose
  let := hP.choose_spec.choose
  let τ (i : Fin (s + 1)) (p : (Fin s → ℂ) × PUnit.{1}) : borelApproximation PUnit.{1} s :=
    let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
    BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
      ⟨v, by intro hv; have h := congrFun hv i; simp [v] at h⟩ p.2
  suffices aux : ∀ (n : ℕ) (hcast : n = s)
      [cN : ChartedSpace (Fin n → ℂ) (borelApproximation PUnit.{1} s)]
      [mN : IsManifold 𝓘(ℂ, Fin n → ℂ) ω (borelApproximation PUnit.{1} s)],
      (∀ i, IsLocalDiffeomorph (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin 0 → ℂ))
        𝓘(ℂ, Fin n → ℂ) ω (τ i)) →
      let c := complexChartRealCharts n (borelApproximation PUnit.{1} s)
      letI := c
      let o := complexChartTauOrientationData n (borelApproximation PUnit.{1} s)
      letI := Eq.ndrec (motive := fun j => ChartedSpace (Fin (2 * j) → ℝ)
        (borelApproximation PUnit.{1} s)) c hcast
      BorelStageComplexOrientation s
        (Eq.rec (motive := fun j h => @HomologicalOrientation (borelApproximation PUnit.{1} s)
          (Fin (2 * j) → ℝ) _ _ _ _ _ (Eq.ndrec (motive := fun k =>
            ChartedSpace (Fin (2 * k) → ℝ) (borelApproximation PUnit.{1} s)) c h) (2 * j)) o hcast) by
    let := hP.choose_spec.choose_spec.choose
    let := hP.choose_spec.choose_spec.choose_spec.1
    exact aux (0 + s) (Nat.zero_add s) hP.choose_spec.choose_spec.choose_spec.2
  intro n hn
  subst n
  intro cN mN ht
  let e : ↥(borelApproximation PUnit.{1} s) ≃ₜ ComplexProjectiveSpace s :=
    (finiteModelProjectiveProjection_point_isHomeomorph s).homeomorph _
  have he (i) (p) : e (τ i p) = (affineChart i).symm p.1 := by
    let v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
      ⟨i.insertNth 1 p.1, by intro hv; have h := congrFun hv i; simp at h⟩
    have hr (j) : ratio i j (e (τ i p)) = v.val j / v.val i :=
      ratio_finiteModelProjectiveProjection_mk PUnit.{1} s v p.2 i j
    have hm : e (τ i p) ∈ affineOpen i := by
      rw [mem_affineOpen_iff, hr]
      simp [v]
    rw [affineChart_symm_apply]
    refine (affineParam_ratio i hm).symm.trans (congrArg (affineParam i) ?_)
    funext j
    rw [hr]
    simp [v]
  have hf : ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω e := by
    intro x
    let i := chartIndex (e x)
    let p := ((affineChart i) (e x), PUnit.unit)
    have hp : τ i p = x := e.injective ((he i p).trans
      ((affineChart i).left_inv (mem_chart_source _ (e x))))
    rw [← hp]
    have h := ht i p
    have hcomp : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin 0 → ℂ))
        𝓘(ℂ, Fin s → ℂ) ω (e ∘ τ i) := by
      rw [show e ∘ τ i = (affineChart i).symm ∘ Prod.fst from funext (he i)]
      exact (contMDiff_affineChart_symm i ω).comp contMDiff_fst
    refine ((hcomp _).comp _ h.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
    exact h.localInverse_eventuallyEq_right.symm.mono fun _ hz => congrArg e hz
  have hg : ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω e.symm := by
    intro y
    let i := chartIndex y
    have hy : y ∈ (affineChart i).source := mem_chart_source _ y
    have hc := (contMDiffOn_affineChart i ω).contMDiffAt
      (show affineOpen i ∈ nhds y by rw [← affineChart_source]; exact (affineChart i).open_source.mem_nhds hy)
    have hp := hc.prodMk (contMDiffAt_const (I' := 𝓘(ℂ, Fin 0 → ℂ)) (c := PUnit.unit))
    refine ((ht i _).contMDiffAt.comp y hp).congr_of_eventuallyEq ?_
    filter_upwards [(affineChart i).open_source.mem_nhds hy] with z hz
    apply e.injective
    exact (e.apply_symm_apply z).trans ((he i ((affineChart i) z, PUnit.unit)).trans
      ((affineChart i).left_inv hz)).symm
  let d : Diffeomorph 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ)
      (borelApproximation PUnit.{1} s) (ComplexProjectiveSpace s) ω :=
    ⟨e.toEquiv, hf, hg⟩
  let := complexChartRealCharts s (borelApproximation PUnit.{1} s)
  apply (borelStageComplexOrientation_iff s _).2
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  intro φ hφ hy
  let f : pointComplementPair x ⟶ pointComplementPair (e x) :=
    TopPair.ofSubsetHom (TopCat.ofHom e.toContinuousMap) (fun _ hz heq => hz (e.injective heq))
  have h := congrArg (fun g => HomologicalComplex.homologyMap g (2 * s))
    (TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) f)
  simp only [HomologicalComplex.homologyMap_comp] at h
  let z := (uliftIntHomologyIso (borelApproximation PUnit.{1} s) (2 * s)).hom
    ((complexChartTauOrientationData s (borelApproximation PUnit.{1} s)).fundamentalClass
      (Module.finrank_fin_fun ℝ))
  refine (ConcreteCategory.congr_hom h z).symm.trans ?_
  refine (congrArg (relativeHomologyMap ℤ (2 * s) f)
    (complexChartTauOrientationData_spec s _ x (e.transOpenPartialHomeomorph φ)
      (d.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl hφ) hy)).trans ?_
  exact chartLocalClass_homeomorph s e φ x hy

local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

theorem virtualBorelPushforward_fundamental_component
    {Y B : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [TopologicalSpace B] [T2Space B] [CompactSpace B]
    (v b b' s q : ℕ) (hb : b = b') (hs : s ≤ v) (hshift : s + 2 * b = q + v)
    [ChartedSpace (Fin v → ℝ) Y] [c : ChartedSpace (Fin (2 * b) → ℝ) B]
    (oY : HomologicalOrientation Y (Fin v → ℝ) v)
    (oB : HomologicalOrientation B (Fin (2 * b) → ℝ) (2 * b))
    (p : TopCat.of Y ⟶ TopCat.of B) (w : DirectSum ℕ (Hβ(TopCat.of Y))) :
    (HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (TopCat.of B)).inv q).hom
      ((@virtualBorelPushforward ℂ _ (TopCat.of Y) B _ _ (2 * b') v
          (Eq.ndrec (motive := fun n => ChartedSpace (Fin (2 * n) → ℝ) B) c hb) _
          (Eq.rec (motive := fun n h => @HomologicalOrientation B (Fin (2 * n) → ℝ)
            _ _ _ _ _ (Eq.ndrec (motive := fun j => ChartedSpace (Fin (2 * j) → ℝ) B) c h)
            (2 * n)) oB hb) p (coefficientFundamentalClass ℂ v Y oY) w) q) =
      bettiOrientedGysinPushforward ℂ v (2 * b) Y B oY oB p s q hshift (w s) := by
  subst b'
  have hq : q = 2 * b - (v - s) := by omega
  subst q
  let t := 2 * b - (v - s)
  let z := coefficientFundamentalClass ℂ v Y oY
  rw [betti_hc_cochain_comparison_unique ℂ _ _ ((betti_hc_cochain_comparison ℂ).choose_spec.1 _)]
  change cohomologyModelInvFun ℂ (TopCat.of B) t
    ((virtualBorelPushforward ℂ (2 * b) v oB p z w) t) =
    bettiOrientedGysinPushforward ℂ v (2 * b) Y B oY oB p s t hshift (w s)
  obtain ⟨L, hL⟩ := virtualBorelPushforward_linear ℂ (2 * b) v oB p z
  rw [← hL]
  induction w using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, DirectSum.add_apply, map_add, hx, hy, DirectSum.add_apply, map_add]
  | of j x =>
    rw [hL, virtualBorelPushforward_of]
    by_cases hj : j = s
    · subst j
      have hk : v - s ≤ 2 * b := by omega
      rw [dite_eq_left ⟨hs, hk⟩, DirectSum.of_eq_same, DirectSum.of_eq_same]
      have hg := bettiOrientedGysinPushforward_eq_nat ℂ v (2 * b) Y B oY oB p s t hshift x
      refine Eq.trans ?_ (cohomologyModelInvFun_fun ℂ (TopCat.of B) t _)
      apply congrArg (cohomologyModelInvFun ℂ (TopCat.of B) t)
      refine Eq.trans ?_ hg.symm
      apply (capFundamentalClass_bijective ℂ (2 * b) B oB t (v - s) (Nat.sub_add_cancel hk)).1
      refine Eq.trans ?_ (complexOrientedGysinPushforwardNat_cap ℂ v (2 * b) Y B oY oB p
        s t hshift hs (cohomologyModelFun ℂ (TopCat.of Y) s x)).symm
      refine (poincareDual_spec ℂ (2 * b) B oB (v - s) hk _).trans ?_
      exact congrArg (homologyMap ℂ (v - s) p)
        (tauCap_capFundamentalClass_modelFun ℂ s (v - s) (Nat.add_sub_of_le hs) oY x)
    · rw [DirectSum.of_eq_of_ne (β := Hβ(TopCat.of Y)) j s x (Ne.symm hj), map_zero]
      split_ifs with h
      · have hne : t ≠ 2 * b - (v - j) := by dsimp [t]; omega
        rw [DirectSum.of_eq_of_ne (β := fun k => ↥(Cohomology ℂ (TopCat.of B) k)) _ _ _ hne, map_zero]
      · simp

theorem virtualBorelPushforward_component_eq_bettiOrientedGysinPushforward
    {Y B : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [TopologicalSpace B] [T2Space B] [CompactSpace B]
    (m q : ℕ)
    [ChartedSpace (Fin (2 * (m + (q + 2 * m))) → ℝ) Y]
    [c : ChartedSpace (Fin (2 * (0 + (q + 2 * m))) → ℝ) B]
    (oY : HomologicalOrientation Y (Fin (2 * (m + (q + 2 * m))) → ℝ) (2 * (m + (q + 2 * m))))
    (oB : HomologicalOrientation B (Fin (2 * (0 + (q + 2 * m))) → ℝ) (2 * (0 + (q + 2 * m))))
    (p : TopCat.of Y ⟶ TopCat.of B) (w : DirectSum ℕ (Hβ(TopCat.of Y))) :
    let s := q + 2 * m
    let hcast := Nat.zero_add s
    (HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (TopCat.of B)).inv q).hom
      ((@virtualBorelPushforward ℂ _ (TopCat.of Y) B _ _ (2 * s) (2 * (m + s))
          (Eq.ndrec (motive := fun n => ChartedSpace (Fin (2 * n) → ℝ) B) c hcast) _
          (Eq.rec (motive := fun n h => @HomologicalOrientation B (Fin (2 * n) → ℝ)
            _ _ _ _ _ (Eq.ndrec (motive := fun j => ChartedSpace (Fin (2 * j) → ℝ) B) c h)
            (2 * n)) oB hcast) p (coefficientFundamentalClass ℂ (2 * (m + s)) Y oY) w) q) =
      bettiOrientedGysinPushforward ℂ (2 * (m + s)) (2 * (0 + s)) Y B oY oB p s q
        (by omega) (w s) :=
  virtualBorelPushforward_fundamental_component _ _ _ _ _ (Nat.zero_add (q + 2 * m))
    (by omega) (by omega) oY oB p w

theorem bettiHcComparison_inv_cohomologyMap_finiteModelInclusion
    (q s : ℕ) (hqs : q ≤ s)
    (x : Cohomology ℂ (borelApproximation PUnit.{1} s) q) :
    (HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit.{1} q)).inv q).hom
      (cohomologyMap ℂ q (finiteModelInclusion PUnit.{1} q s hqs) x) =
      borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} q s hqs
        ((HomologicalComplex.homologyMap
          ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit.{1} s)).inv q).hom x) := by
  let f := finiteModelInclusion PUnit.{1} q s hqs
  let c := (betti_hc_cochain_comparison ℂ).choose
  have h : singularCochainComplexMap ℂ f ≫ (c _).inv =
      (c _).inv ≫ TopCat.singularCochainComplexMap
        (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f := by
    rw [Iso.comp_inv_eq, Category.assoc,
      (betti_hc_cochain_comparison ℂ).choose_spec.2.1 f, Iso.inv_hom_id_assoc]
  have hh := congrArg (fun g => HomologicalComplex.homologyMap g q) h
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hh
  rw [borelStabilityEquiv_apply]
  exact ConcreteCategory.congr_hom hh x

end HodgeAtoms
