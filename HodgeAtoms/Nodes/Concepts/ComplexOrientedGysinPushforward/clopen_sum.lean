module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.gysin_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_analytic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.point_map_open_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.excision_local_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
  TauCeti Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- An open immersion of smooth projective complex varieties of one dimension pushes the chart
class of a point to the chart class of its image. -/
private theorem chartLocalClass_pointMap (U X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [SmoothOfRelativeDimension d U.hom] [SmoothOfRelativeDimension d X.hom] [IsProjective U.hom]
    [IsProjective X.hom] (j : U ⟶ X) [IsOpenImmersion j.left] (x : ComplexPoint U)
    (q : pointComplementPair x ⟶ pointComplementPair (Point.map j x))
    (hq : ∀ u, TopPair.Hom.fst q u = Point.map j u)
    (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin d → ℂ))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X))
    (hx : Point.map j x ∈ φ.source) :
    relativeHomologyMap ℤ (2 * d) q
        (chartLocalClass d (chartAt (Fin d → ℂ) x) x (mem_chart_source _ x)) =
      chartLocalClass d φ (Point.map j x) hx := by
  obtain ⟨ψ, hψ, hxψ, hψx, hψt, hψs⟩ := capLocalization_chartPush U X d j
    (chartAt (Fin d → ℂ) x) contMDiffOn_chart contMDiffOn_chart_symm x (mem_chart_source _ x)
  rw [chartLocalClass_eq d φ ψ hφ hψ (Point.map j x) hx hxψ]
  set e := chartAt (Fin d → ℂ) x with he_def
  have hs : IsOpen (e.source ∩ e ⁻¹' ψ.target) := e.isOpen_inter_preimage ψ.open_target
  set e' := e.restr (e.source ∩ e ⁻¹' ψ.target) with he'_def
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint U) :=
    IsManifold.chart_mem_maximalAtlas x
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint U) :=
    restr_mem_maximalAtlas _ he hs
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hxe' : x ∈ e'.source := by
    rw [he'_def, OpenPartialHomeomorph.restr_source' _ _ hs]
    refine ⟨hxe, hxe, ?_⟩
    show e x ∈ ψ.target
    rw [← hψx]; exact ψ.map_source hxψ
  have hT : e'.target = ψ.target := by
    rw [he'_def, OpenPartialHomeomorph.restr_target, hs.interior_eq]
    ext w
    constructor
    · rintro ⟨hw, -, h⟩
      have h' : e (e.symm w) ∈ ψ.target := h
      rwa [e.right_inv hw] at h'
    · intro hw
      have hw' : w ∈ e.target := hψt hw
      refine ⟨hw', e.map_target hw', ?_⟩
      show e (e.symm w) ∈ ψ.target
      rwa [e.right_inv hw']
  have hp : e' x = ψ (Point.map j x) := hψx.symm
  set P := chartTargetInverseAtSourcePairMap d e' x with hP_def
  have hP : ∀ u : e'.target, TopPair.Hom.fst P u = e'.symm u.1 := fun _ => rfl
  have hPq : ∀ u : e'.target, TopPair.Hom.fst (P ≫ q) u = ψ.symm u.1 := by
    intro u
    show TopPair.Hom.fst q (TopPair.Hom.fst P u) = ψ.symm u.1
    rw [hq, hψs]
    rfl
  rw [chartLocalClass_eq d e e' he he' x hxe hxe',
    chartLocalClass_eq_map_of_inverse d e' x hxe' e'.target (e' x) rfl rfl P hP,
    chartLocalClass_eq_map_of_inverse d ψ (Point.map j x) hxψ e'.target (e' x) hT hp (P ≫ q) hPq,
    relativeHomologyMap_comp]
  rfl

/-- Naturality of the map from absolute to relative homology. -/
private theorem relativeHomologyProjection_map (n : ℕ) {A B : TopPair.{0}} (q : A ⟶ B)
    (z : Homology ℤ A.fst n) :
    (relativeHomologyProjection ℤ B n).hom (homologyMap ℤ n (TopPair.Hom.fst q) z) =
      relativeHomologyMap ℤ n q ((relativeHomologyProjection ℤ A n).hom z) := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) q)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact (ConcreteCategory.congr_hom h z).symm

/-- The integral fundamental class of a compact complex manifold covered by disjoint open
embeddings of projective complex varieties is the sum of their fundamental classes. -/
private theorem fundamentalClass_eq_sum_components (d : ℕ) (X : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension d X.hom] [IsProjective X.hom] {r : ℕ}
    (Y : Fin r → Over (Spec (CommRingCat.of ℂ))) (i : ∀ a, Y a ⟶ X)
    [∀ a, IsOpenImmersion (i a).left] [∀ a, SmoothOfRelativeDimension d (Y a).hom]
    [∀ a, IsProjective (Y a).hom]
    (hdisj : ∀ a b x y, Point.map (i a) x = Point.map (i b) y → a = b)
    (hcover : ∀ y, ∃ a x, Point.map (i a) x = y)
    [ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint X)]
    (o : HomologicalOrientation (ComplexPoint X) (Fin (2 * d) → ℝ) (2 * d))
    (ho : ∀ (y : ComplexPoint X) (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin d → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X) → ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
          ((uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * d)).hom
            (o.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass d φ y hy)
    [∀ a, ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint (Y a))]
    (oY : ∀ a, HomologicalOrientation (ComplexPoint (Y a)) (Fin (2 * d) → ℝ) (2 * d))
    (hoY : ∀ a (y : ComplexPoint (Y a))
      (φ : OpenPartialHomeomorph (ComplexPoint (Y a)) (Fin d → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint (Y a)) → ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
          ((uliftIntHomologyIso (TopCat.of (ComplexPoint (Y a))) (2 * d)).hom
            ((oY a).fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass d φ y hy) :
    ∑ a, homologyMap ℤ (2 * d) (TopCat.ofHom (Point.continuousMap (i a)))
        ((uliftIntHomologyIso (TopCat.of (ComplexPoint (Y a))) (2 * d)).hom
          ((oY a).fundamentalClass (Module.finrank_fin_fun ℝ))) =
      (uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * d)).hom
        (o.fundamentalClass (Module.finrank_fin_fun ℝ)) := by
  classical
  set γ := ∑ a, homologyMap ℤ (2 * d) (TopCat.ofHom (Point.continuousMap (i a)))
    ((uliftIntHomologyIso (TopCat.of (ComplexPoint (Y a))) (2 * d)).hom
      ((oY a).fundamentalClass (Module.finrank_fin_fun ℝ))) with hγ
  have hy : ∀ y : ComplexPoint X,
      (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom γ =
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
          ((uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * d)).hom
            (o.fundamentalClass (Module.finrank_fin_fun ℝ))) := by
    intro y
    obtain ⟨a, x, rfl⟩ := hcover y
    rw [ho _ _ (IsManifold.chart_mem_maximalAtlas (Point.map (i a) x)) (mem_chart_source _ _),
      hγ]
    refine (map_sum _ _ _).trans ((Finset.sum_eq_single a ?_ ?_).trans ?_)
    rotate_left
    rotate_left
    · let q : pointComplementPair x ⟶ pointComplementPair (Point.map (i a) x) :=
        TopPair.ofSubsetHom (TopCat.ofHom (Point.continuousMap (i a))) (fun u hu h =>
          hu ((pointMap_isOpenEmbedding_and_range (i a)).1.injective h))
      refine (relativeHomologyProjection_map (2 * d) q _).trans ?_
      rw [hoY a x _ (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)]
      exact chartLocalClass_pointMap (Y a) X d (i a) x q (fun _ => rfl) _
        (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
    · intro b _ hb
      let q : TopPair.ofSubset (X := TopCat.of (ComplexPoint (Y b))) Set.univ ⟶
          pointComplementPair (Point.map (i a) x) :=
        TopPair.ofSubsetHom (TopCat.ofHom (Point.continuousMap (i b))) (fun u _ h =>
          hb (hdisj b a u x h))
      refine (relativeHomologyProjection_map (2 * d) q _).trans ?_
      have : Subsingleton (RelativeHomology ℤ
          (TopPair.ofSubset (X := TopCat.of (ComplexPoint (Y b))) Set.univ) (2 * d)) :=
        ModuleCat.subsingleton_of_isZero
          (relative_homology_equal_pair_isZero (2 * d) (ComplexPoint (Y b)))
      exact (congrArg (relativeHomologyMap ℤ (2 * d) q) (Subsingleton.elim _ 0)).trans (map_zero _)
    · simp
  have key : (uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * d)).hom
      ((uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * d)).inv γ) = γ :=
    Iso.inv_hom_id_apply (uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * d)) γ
  have h := eq_fundamentalClass_of_relativeHomologyProjection o
    ((uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * d)).inv γ) (fun y =>
      (congrArg (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom key).trans
        (hy y))
  exact key.symm.trans (congrArg (uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * d)).hom h)

/-- The same decomposition of the fundamental class with rational coefficients. -/
private theorem coefficientFundamentalClass_eq_sum_components (d : ℕ)
    (X : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension d X.hom] [IsProjective X.hom] {r : ℕ}
    (Y : Fin r → Over (Spec (CommRingCat.of ℂ))) (i : ∀ a, Y a ⟶ X)
    [∀ a, IsOpenImmersion (i a).left] [∀ a, SmoothOfRelativeDimension d (Y a).hom]
    [∀ a, IsProjective (Y a).hom]
    (hdisj : ∀ a b x y, Point.map (i a) x = Point.map (i b) y → a = b)
    (hcover : ∀ y, ∃ a x, Point.map (i a) x = y)
    [ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint X)]
    (o : HomologicalOrientation (ComplexPoint X) (Fin (2 * d) → ℝ) (2 * d))
    (ho : ∀ (y : ComplexPoint X) (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin d → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X) → ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
          ((uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * d)).hom
            (o.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass d φ y hy)
    [∀ a, ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint (Y a))]
    (oY : ∀ a, HomologicalOrientation (ComplexPoint (Y a)) (Fin (2 * d) → ℝ) (2 * d))
    (hoY : ∀ a (y : ComplexPoint (Y a))
      (φ : OpenPartialHomeomorph (ComplexPoint (Y a)) (Fin d → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint (Y a)) → ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
          ((uliftIntHomologyIso (TopCat.of (ComplexPoint (Y a))) (2 * d)).hom
            ((oY a).fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass d φ y hy) :
    coefficientFundamentalClass ℚ (2 * d) (ComplexPoint X) o =
      ∑ a, homologyMap ℚ (2 * d) (TopCat.ofHom (Point.continuousMap (i a)))
        (coefficientFundamentalClass ℚ (2 * d) (ComplexPoint (Y a)) (oY a)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnat, -, -⟩ :=
    generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)
  rw [coefficientFundamentalClass_value,
    ← fundamentalClass_eq_sum_components d X Y i hdisj hcover o ho oY hoY, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coefficientFundamentalClass_value]
  exact hnat _ _ _ _ _

/-- Moving a degree cast through a sum of pushforwards. -/
private theorem cast_sum_homologyMap {r n k : ℕ} (h : n = k) {M : TopCat.{0}}
    {N : Fin r → TopCat.{0}} (f : ∀ a, N a ⟶ M) (c : ∀ a, Homology ℚ (N a) n)
    (h' : (Homology ℚ M n : Type) = (Homology ℚ M k : Type))
    (h'' : ∀ a, (Homology ℚ (N a) n : Type) = (Homology ℚ (N a) k : Type)) :
    cast h' (∑ a, homologyMap ℚ n (f a) (c a)) =
      ∑ a, homologyMap ℚ k (f a) (cast (h'' a) (c a)) := by
  subst h
  simp only [cast_eq]

/-- **Gysin pushforward from a disjoint union.** If smooth projective varieties `Y a` of
dimension `d` embed openly in `X` with disjoint images covering it, the oriented pushforward
from `X` is the sum of the pushforwards of the restrictions from the `Y a`. -/
theorem complexOrientedGysinPushforwardNat_eq_sum_components (d nZ : ℕ)
    (X : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension d X.hom] [IsProjective X.hom] {r : ℕ}
    (Y : Fin r → Over (Spec (CommRingCat.of ℂ))) (i : ∀ a, Y a ⟶ X)
    [∀ a, IsOpenImmersion (i a).left] [∀ a, SmoothOfRelativeDimension d (Y a).hom]
    [∀ a, IsProjective (Y a).hom]
    (hdisj : ∀ a b x y, Point.map (i a) x = Point.map (i b) y → a = b)
    (hcover : ∀ y, ∃ a x, Point.map (i a) x = y)
    [ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint X)]
    (o : HomologicalOrientation (ComplexPoint X) (Fin (2 * d) → ℝ) (2 * d))
    (ho : ∀ (y : ComplexPoint X) (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin d → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X) → ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
          ((uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * d)).hom
            (o.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass d φ y hy)
    [∀ a, ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint (Y a))]
    (oY : ∀ a, HomologicalOrientation (ComplexPoint (Y a)) (Fin (2 * d) → ℝ) (2 * d))
    (hoY : ∀ a (y : ComplexPoint (Y a))
      (φ : OpenPartialHomeomorph (ComplexPoint (Y a)) (Fin d → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint (Y a)) → ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
          ((uliftIntHomologyIso (TopCat.of (ComplexPoint (Y a))) (2 * d)).hom
            ((oY a).fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass d φ y hy)
    (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ChartedSpace (Fin nZ → ℝ) Z]
    (oZ : HomologicalOrientation Z (Fin nZ → ℝ) nZ)
    (π : TopCat.of (ComplexPoint X) ⟶ TopCat.of Z)
    (m t : ℕ) (hshift : m + nZ = t + 2 * d)
    (α : Cohomology ℚ (TopCat.of (ComplexPoint X)) m) :
    complexOrientedGysinPushforwardNat ℚ (2 * d) nZ (ComplexPoint X) Z o oZ π m t hshift α =
      ∑ a, complexOrientedGysinPushforwardNat ℚ (2 * d) nZ (ComplexPoint (Y a)) Z (oY a) oZ
        (TopCat.ofHom (Point.continuousMap (i a)) ≫ π) m t hshift
        (cohomologyMap ℚ m (TopCat.ofHom (Point.continuousMap (i a))) α) := by
  by_cases hm : m ≤ 2 * d
  swap
  · rw [complexOrientedGysinPushforwardNat_eq_zero_of_lt ℚ _ _ _ _ _ _ _ _ _ _ (not_le.1 hm),
      LinearMap.zero_apply]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [complexOrientedGysinPushforwardNat_eq_zero_of_lt ℚ _ _ _ _ _ _ _ _ _ _ (not_le.1 hm),
      LinearMap.zero_apply]
  obtain ⟨k, hk⟩ : ∃ k, m + k = 2 * d := ⟨2 * d - m, by omega⟩
  obtain rfl : k = 2 * d - m := by omega
  have htk : t + (2 * d - m) = nZ := by omega
  apply (capFundamentalClass_bijective ℚ nZ Z oZ t (2 * d - m) htk).injective
  rw [map_sum]
  refine (complexOrientedGysinPushforwardNat_cap ℚ (2 * d) nZ (ComplexPoint X) Z o oZ π m t
    hshift hm α).trans ?_
  have hsum : capFundamentalClass ℚ (2 * d) (ComplexPoint X) o m (2 * d - m) hk α =
      ∑ a, homologyMap ℚ (2 * d - m) (TopCat.ofHom (Point.continuousMap (i a)))
        (capFundamentalClass ℚ (2 * d) (ComplexPoint (Y a)) (oY a) m (2 * d - m) hk
          (cohomologyMap ℚ m (TopCat.ofHom (Point.continuousMap (i a))) α)) := by
    rw [capFundamentalClass_standard,
      coefficientFundamentalClass_eq_sum_components d X Y i hdisj hcover o ho oY hoY,
      cast_sum_homologyMap hk.symm _ _ _ (fun a => congrArg
        (fun j => (Homology ℚ (TopCat.of (ComplexPoint (Y a))) j : Type)) hk.symm), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [capFundamentalClass_standard]
    exact (standardCapCohomologyLinear_naturality ℚ _ _ _ _ _).symm
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (complexOrientedGysinPushforwardNat_cap ℚ (2 * d) nZ (ComplexPoint (Y a)) Z
    (oY a) oZ _ m t hshift hm _).symm
  rw [homologyMap_comp, LinearMap.comp_apply]

end HodgeAtoms
