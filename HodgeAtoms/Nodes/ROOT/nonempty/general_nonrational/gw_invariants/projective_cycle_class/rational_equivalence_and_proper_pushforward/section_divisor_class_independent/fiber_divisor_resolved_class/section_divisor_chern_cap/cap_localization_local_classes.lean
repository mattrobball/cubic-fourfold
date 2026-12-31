module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.rational_fundamental_chart_local
public import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_complex_cross
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_radial
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.projection
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.NormalSlicePurity

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology
  AlgebraicTopology.Singular MonoidalCategory CartesianMonoidalCategory TauCeti Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- At a point of a projective variety the local image of the fundamental class is the standard
class carried by any holomorphic chart. -/
@[blueprint "HodgeAtoms.capLocalization_fundamentalLocal"]
theorem capLocalization_fundamentalLocal
    (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension N Y.hom] [IsProjective Y.hom]
    (φ : OpenPartialHomeomorph (ComplexPoint Y) (Fin N → ℂ))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω (ComplexPoint Y))
    (y : ComplexPoint Y) (hy : y ∈ φ.source) :
    ((TopPair.ofSubset (X := TopCat.of (ComplexPoint Y)) ({y}ᶜ)).singularHomologyπ
        (ModuleCat.of ℚ ℚ) (2 * N)).hom (rationalFundamentalClass N Y) =
      (TopPair.singularHomologyMap (chartModelEmbeddingPair N φ y hy) (ModuleCat.of ℚ ℚ)
          (2 * N)).hom
        ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ N) (2 * N)).hom
          (standardComplexLocalClass ℚ N)) := by
  have h1 := ConcreteCategory.congr_hom
    (relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℚ (pointComplementPair y) (2 * N))
    (rationalFundamentalClass N Y)
  have h2 := ConcreteCategory.congr_hom
    (relativeHomologyTauCetiIso_naturality ℚ (chartModelEmbeddingPair N φ y hy) (2 * N))
    (standardComplexLocalClass ℚ N)
  exact h1.symm.trans ((congrArg (fun t =>
    (relativeHomologyTauCetiIso ℚ (pointComplementPair y) (2 * N)).hom t)
    (rationalFundamentalClass_chartLocal N Y φ hφ y hy)).trans h2)

/-- The cross product formula, with rational coefficients, for the standard complex classes of
`ℂ` and `ℂ^k`, in degrees `2`, `2 * k` and `2 * (k + 1)`. -/
@[blueprint "HodgeAtoms.capLocalization_classCross"]
theorem capLocalization_classCross (k : ℕ) (h : 2 * 1 + 2 * k = 2 * (k + 1))
    (κ : TopCat.of (Fin 1 → ℂ) ⊗ TopCat.of (Fin k → ℂ) ⟶ TopCat.of (Fin (k + 1) → ℂ))
    (hκ : ∀ w, (κ w : Fin (k + 1) → ℂ) =
      Fin.cons ((fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w : Fin 1 → ℂ) 0)
        (snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w))
    (hmaps : Set.MapsTo κ
      (fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set _) ∪
        snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set _))
      ({0}ᶜ : Set (Fin (k + 1) → ℂ))) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap κ hmaps) (ModuleCat.of ℚ ℚ)
        (2 * (k + 1))).hom
      ((TopPair.singularHomologyCoefficientMap (λ_ (ModuleCat.of ℚ ℚ)).hom _ (2 * (k + 1))).hom
        ((TopCat.singularHomologyCrossRelPair (TopCat.of (Fin 1 → ℂ))
            (TopCat.of (Fin k → ℂ)) ({0}ᶜ : Set _) ({0}ᶜ : Set _)
            (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) (2 * 1) (2 * k) (2 * (k + 1)) h).hom
          (((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ 1) (2 * 1)).hom
              (standardComplexLocalClass ℚ 1)) ⊗ₜ
            ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ k) (2 * k)).hom
              (standardComplexLocalClass ℚ k))))) =
      (relativeHomologyTauCetiIso ℚ (puncturedPair ℂ (k + 1)) (2 * (k + 1))).hom
        (standardComplexLocalClass ℚ (k + 1)) := by
  have key : ∀ (a b c : ℕ) (ha : 1 * 2 = a) (hb : k * 2 = b) (hc : (k + 1) * 2 = c)
      (h : a + b = c),
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap κ hmaps) (ModuleCat.of ℚ ℚ) c).hom
        ((TopPair.singularHomologyCoefficientMap (λ_ (ModuleCat.of ℚ ℚ)).hom _ c).hom
          ((TopCat.singularHomologyCrossRelPair (TopCat.of (Fin 1 → ℂ))
              (TopCat.of (Fin k → ℂ)) ({0}ᶜ : Set _) ({0}ᶜ : Set _)
              (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) a b c h).hom
            (((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ 1) a).hom
                (ha ▸ standardComplexLocalClassMul 1)) ⊗ₜ
              ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ k) b).hom
                (hb ▸ standardComplexLocalClassMul k))))) =
        (relativeHomologyTauCetiIso ℚ (puncturedPair ℂ (k + 1)) c).hom
          (hc ▸ standardComplexLocalClassMul (k + 1)) := by
    intro a b c ha hb hc h
    subst ha hb hc
    exact capLocalization_complexCross k h κ hκ hmaps
  exact key (2 * 1) (2 * k) (2 * (k + 1)) (Nat.mul_comm 1 2) (Nat.mul_comm k 2)
    (Nat.mul_comm (k + 1) 2) h

/-- The normal class of a smooth closed support of complex codimension one is the standard class of
the normal line carried by the flattened model. -/
@[blueprint "HodgeAtoms.capLocalization_normalClass"]
theorem capLocalization_normalClass (U Z : Over (Spec (CommRingCat.of ℂ))) (q : Z ⟶ U)
    [IsClosedImmersion q.left] (k d : ℕ) [SmoothOfRelativeDimension k Z.hom]
    [SmoothOfRelativeDimension d U.hom] (z : ComplexPoint Z) (hzV : Point.map q z ∈
      (⊤ : TopologicalSpace.Opens (ComplexPoint U)))
    (hd : d - k = 1) (h2 : 2 * (d - k) = 2)
    (ε : (Fin 1 → ℂ) ≃L[ℂ] (Fin (d - k) → ℂ)) (hε : ∀ v i, ε v i = v 0)
    (τ : puncturedPair ℂ 1 ⟶ smoothClosedSupportNeighborhoodPair U Z q k d z ⊤ hzV)
    (hτ : ∀ v : Fin 1 → ℂ, TopPair.Hom.fst τ v =
      TopPair.Hom.fst (smoothClosedSupportNeighborhoodPairIso U Z q k d z ⊤ hzV).hom
        (0, ε v)) :
    (relativeHomologyTauCetiIso ℚ (smoothClosedSupportNeighborhoodPair U Z q k d z ⊤ hzV) 2).hom
        (h2 ▸ smoothClosedSupportNormalClass U Z q k d z ⊤ hzV) =
      (TopPair.singularHomologyMap τ (ModuleCat.of ℚ ℚ) 2).hom
        ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ 1) 2).hom
          (standardComplexLocalClass ℚ 1)) := by
  have hεm : Set.MapsTo (TopCat.ofHom (X := Fin 1 → ℂ) (Y := Fin (d - k) → ℂ)
      ⟨ε, ε.continuous⟩) ({0}ᶜ) ({0}ᶜ) := by
    intro v hv h0
    exact hv (ε.injective (h0.trans (map_zero ε).symm))
  let e : puncturedPair ℂ 1 ⟶ puncturedPair ℂ (d - k) := TopPair.ofSubsetMap _ hεm
  have hcast : ∀ (c : ℕ) (hc : c = 1) (h2c : 2 * c = 2) (ε' : (Fin 1 → ℂ) ≃L[ℂ] (Fin c → ℂ))
      (hε' : ∀ v i, ε' v i = v 0)
      (hm : Set.MapsTo (TopCat.ofHom (X := Fin 1 → ℂ) (Y := Fin c → ℂ) ⟨ε', ε'.continuous⟩)
        ({0}ᶜ) ({0}ᶜ)),
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hm : puncturedPair ℂ 1 ⟶
          puncturedPair ℂ c) (ModuleCat.of ℚ ℚ) 2).hom
        ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ 1) 2).hom
          (standardComplexLocalClass ℚ 1)) =
        (relativeHomologyTauCetiIso ℚ (puncturedPair ℂ c) 2).hom
          (h2c ▸ standardComplexLocalClass ℚ c) := by
    intro c hc h2c ε' hε' hm
    subst hc
    have hid : (TopPair.ofSubsetMap _ hm : puncturedPair ℂ 1 ⟶ puncturedPair ℂ 1) = 𝟙 _ := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
      ext v i
      change ε' v i = v i
      rw [hε', Subsingleton.elim i 0]
    rw [hid, TopPair.singularHomologyMap_id]
    rfl
  have hnormal : ∀ (m : ℕ) (hm : 2 * (d - k) = m),
      (relativeHomologyTauCetiIso ℚ
          (smoothClosedSupportNeighborhoodPair U Z q k d z ⊤ hzV) m).hom
        (hm ▸ smoothClosedSupportNormalClass U Z q k d z ⊤ hzV) =
      (TopPair.singularHomologyMap (normalSliceSection (Fin k → ℂ) (d - k) ≫
          (smoothClosedSupportNeighborhoodPairIso U Z q k d z ⊤ hzV).hom)
          (ModuleCat.of ℚ ℚ) m).hom
        ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ (d - k)) m).hom
          (hm ▸ standardComplexLocalClass ℚ (d - k))) := by
    intro m hm
    subst hm
    have hn : smoothClosedSupportNormalClass U Z q k d z ⊤ hzV =
        relativeHomologyMap ℚ (2 * (d - k))
          (smoothClosedSupportNeighborhoodPairIso U Z q k d z ⊤ hzV).hom
          (relativeHomologyMap ℚ (2 * (d - k)) (normalSliceSection (Fin k → ℂ) (d - k))
            (standardComplexLocalClass ℚ (d - k))) := by
      rw [← normalSliceRelativeHomologyIso_inv]
      rfl
    have h3 := ConcreteCategory.congr_hom (relativeHomologyTauCetiIso_naturality ℚ
      (normalSliceSection (Fin k → ℂ) (d - k) ≫
        (smoothClosedSupportNeighborhoodPairIso U Z q k d z ⊤ hzV).hom) (2 * (d - k)))
      (standardComplexLocalClass ℚ (d - k))
    refine Eq.trans ?_ h3
    refine congrArg _ ?_
    rw [hn, Functor.map_comp]
    rfl
  rw [hnormal 2 h2, ← hcast (d - k) hd h2 ε hε hεm]
  have hτ' : τ = e ≫ normalSliceSection (Fin k → ℂ) (d - k) ≫
      (smoothClosedSupportNeighborhoodPairIso U Z q k d z ⊤ hzV).hom := by
    apply TopPair.hom_ext_of_fst
    ext v : 1
    refine (hτ v).trans ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    dsimp only [e]
    rw [TopPair.ofSubsetMap_fst]
    rfl
  rw [hτ', TopPair.singularHomologyMap_comp e (ModuleCat.of ℚ ℚ)]
  rfl

/-- The radial compression into a ball moves each vector by a positive factor. -/
@[blueprint "HodgeAtoms.capLocalization_univBall"]
theorem capLocalization_univBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E)
    (r : ℝ) (hr : 0 < r) :
    ∃ a : E → ℝ, Continuous a ∧ (∀ v, 0 < a v) ∧ (∀ v, ‖a v • v‖ ≤ r * ‖v‖) ∧
      (∀ v, ‖a v • v‖ < r) ∧ ∀ v, OpenPartialHomeomorph.univBall c r v = c + a v • v := by
  have hsq : ∀ v : E, 1 ≤ Real.sqrt (1 + ‖v‖ ^ 2) := by
    intro v
    rw [Real.one_le_sqrt]
    nlinarith [norm_nonneg v]
  have hpos : ∀ v : E, 0 < Real.sqrt (1 + ‖v‖ ^ 2) := fun v => lt_of_lt_of_le one_pos (hsq v)
  let a : E → ℝ := fun v => r * (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹
  have ha0 : ∀ v, 0 < a v := fun v => mul_pos hr (inv_pos.2 (hpos v))
  have heq : ∀ v, OpenPartialHomeomorph.univBall c r v = c + a v • v := by
    intro v
    rw [OpenPartialHomeomorph.univBall, dite_eq_left hr]
    change r • ((Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • v) + c = _
    rw [smul_smul, add_comm]
  refine ⟨a, ?_, ha0, ?_, ?_, heq⟩
  · exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun v => (hpos v).ne')
  · intro v
    rw [norm_smul, Real.norm_of_nonneg (ha0 v).le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    exact mul_le_of_le_one_right hr.le (inv_le_one_of_one_le₀ (hsq v))
  · intro v
    have h : OpenPartialHomeomorph.univBall c r v ∈ Metric.ball c r := by
      rw [← OpenPartialHomeomorph.univBall_target c hr]
      exact (OpenPartialHomeomorph.univBall c r).map_source (by simp)
    rwa [heq, mem_ball_iff_norm, add_sub_cancel_left] at h

/-- Rescaling the source of a map by a positive factor does not change the map it induces on the
local homology at the origin. -/
@[blueprint "HodgeAtoms.capLocalization_rescale"]
theorem capLocalization_rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : TopCat.{0}} (p : M) (F : TopCat.of E ⟶ M) (hF : ∀ w : E, F w = p ↔ w = 0) (l : E → ℝ)
    (hl : Continuous l) (hl0 : ∀ v, 0 < l v) (g : TopCat.of E ⟶ M)
    (hg : ∀ v : E, g v = F (l v • v)) (hFm : Set.MapsTo F ({0}ᶜ : Set E) ({p}ᶜ : Set M))
    (hgm : Set.MapsTo g ({0}ᶜ : Set E) ({p}ᶜ : Set M)) (n : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap F hFm) (ModuleCat.of ℚ ℚ) n =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap g hgm) (ModuleCat.of ℚ ℚ) n :=
  capLocalization_radial p F Set.univ convex_univ F.hom.continuous.continuousOn
    (fun w _ => hF w) (fun _ => 1) l continuous_const hl (fun _ => one_pos) hl0
    (fun _ => trivial) (fun _ => trivial) F g
    (fun v => (congrArg F (one_smul ℝ v)).symm) hg hFm hgm n

/-- Two open pieces of a variety, one of them inside a resolution, have the same single point over
a point of the common open. -/
@[blueprint "HodgeAtoms.capLocalization_resolution_fiber"]
theorem capLocalization_resolution_fiber (V Y Z : Over (Spec (CommRingCat.of ℂ))) (r : Y ⟶ V)
    (a : Z ⟶ V) (b : Z ⟶ Y) [IsOpenImmersion a.left] [IsOpenImmersion b.left]
    (hresolution : b ≫ r = a) [AlgebraicGeometry.IsIntegral Y.left] [IsSeparated Y.hom]
    (z : ComplexPoint Z) (y : ComplexPoint Y) (h : Point.map r y = Point.map a z) :
    y = Point.map b z := by
  have hbr : b.left ≫ r.left = a.left := congrArg CommaMorphism.left hresolution
  have hpt : y.left ≫ r.left = z.left ≫ a.left := congrArg CommaMorphism.left h
  let W : Y.left.Opens := r.left ⁻¹ᵁ a.left.opensRange
  have hsub : Set.range (W.ι ≫ r.left) ⊆ Set.range a.left := by
    rintro _ ⟨w, rfl⟩
    exact w.2
  let l : W.toScheme ⟶ Z.left := IsOpenImmersion.lift a.left (W.ι ≫ r.left) hsub
  have hl : l ≫ a.left = W.ι ≫ r.left := IsOpenImmersion.lift_fac _ _ _
  have hbW : Set.range b.left ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨x, ?_⟩
    rw [← hbr]
    rfl
  let b' : Z.left ⟶ W.toScheme := IsOpenImmersion.lift W.ι b.left hbW
  have hb' : b' ≫ W.ι = b.left := IsOpenImmersion.lift_fac _ _ _
  have hb'l : b' ≫ l = 𝟙 _ := by
    rw [← cancel_mono a.left, Category.assoc, hl, ← Category.assoc, hb', hbr, Category.id_comp]
  have hyW : Set.range y.left ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨z.left x, ?_⟩
    exact (congrArg (fun f => f x) hpt).symm
  let y' : Spec (CommRingCat.of ℂ) ⟶ W.toScheme := IsOpenImmersion.lift W.ι y.left hyW
  have hy' : y' ≫ W.ι = y.left := IsOpenImmersion.lift_fac _ _ _
  have : Nonempty Z.left := ⟨z.left (IsLocalRing.closedPoint ℂ)⟩
  have : Nonempty W.toScheme := ⟨b' (z.left (IsLocalRing.closedPoint ℂ))⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have hdom : IsDominant b' := by
    have : IsOpenImmersion b' := by
      have : IsOpenImmersion (b' ≫ W.ι) := by rw [hb']; infer_instance
      exact IsOpenImmersion.of_comp b' W.ι
    refine ⟨?_⟩
    exact (b'.isOpenEmbedding.isOpen_range).dense (Set.range_nonempty _)
  have heq : l ≫ b.left = W.ι := by
    refine ext_of_isDominant_of_isSeparated Y.hom ?_ b' ?_
    · rw [Category.assoc, Over.w b, ← Over.w a, ← Category.assoc, hl, Category.assoc, Over.w r]
    · rw [← Category.assoc, hb'l, Category.id_comp, hb']
  have hz : y' ≫ l = z.left := by
    rw [← cancel_mono a.left, Category.assoc, hl, ← Category.assoc, hy', hpt]
  apply Over.OverMorphism.ext
  change y.left = z.left ≫ b.left
  rw [← hz, Category.assoc, heq, hy']

end HodgeAtoms
