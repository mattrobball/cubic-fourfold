module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
public import Other.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance
public import Other.AlgebraicTopology.LocalHomology.ChartPointClassNormalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.neighborhood_excision_bijective
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The integral fundamental class of the complex points of a smooth projective variety

Let `Y` be a smooth connected projective variety over `ℂ` of complex dimension `N`, and
`X = Y(ℂ)` with its analytic topology and complex manifold structure (HodgeConjecture's
`ComplexPoint`). For a holomorphic chart `φ` and a point `x` in its source, `chartLocalClass`
is the class `o_{φ,x}` in `H_{2N}(X, X ∖ {x}; ℤ)`, built from HodgeConjecture's normalized
complex generator `standardComplexLocalClass ℤ N`: translate it to `φ x`, pull it back along
the point-excision map, and transport it by `φ⁻¹` and inclusion. The main theorem says that
exactly one integral class `c ∈ H_{2N}(X; ℤ)` restricts to `o_{φ,x}` at every point and for
every holomorphic chart. It is reduced to three children: chart independence of `o_{φ,x}`,
local consistency of the family `x ↦ o_x`, and the existence and uniqueness of a global class
restricting to a locally consistent family on a compact Hausdorff space with complex charts.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular Filter
open scoped Manifold ContDiff

namespace HodgeAtoms


/-- An invertible complex-linear map acts as the identity on the integral standard complex
local class. `GL_n(ℂ)` is path-connected, so the map is homotopic to the identity through
invertible complex-linear maps, and a homotopy of pair maps induces the identity on integral
relative homology. -/
theorem complexMatrix_preserves_integral_standardComplexLocalClass
    (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) :
    relativeHomologyMap ℤ (2 * d) (complexMatrixPuncturedPairMap d A hA)
        (standardComplexLocalClass ℤ d) =
      standardComplexLocalClass ℤ d := by
  let H := (Matrix.nonempty_complexIsotopyToOne A hA).some
  have h := (complexMatrixPuncturedPairHomotopy d hA H).relativeHomologyMap_apply_eq
    (R := ℤ) (2 * d) (standardComplexLocalClass ℤ d)
  simpa using h.symm

/-- On a small neighborhood of the origin, a continuous map with invertible complex derivative
sends the integral standard local class back to itself. -/
theorem exists_open_integral_complexDifferentiable_localClass_invariance
    (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (U : Set (Fin d → ℂ)) (hU : IsOpen U) (h0U : 0 ∈ U)
    (f : (Fin d → ℂ) → (Fin d → ℂ)) (hf : ContinuousOn f U)
    (hf0 : f 0 = 0)
    (hf' : HasFDerivAt f
      (A.mulVecLin.toContinuousLinearMap : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0) :
    ∃ (V : Set (Fin d → ℂ)) (hVU : V ⊆ U)
        (hf_ne : ∀ z, z ∈ V → z ≠ 0 → f z ≠ 0),
      IsOpen V ∧ 0 ∈ V ∧
      ∀ c : RelativeHomology ℤ (neighborhoodPointComplementPair V 0) (2 * d),
        relativeHomologyMap ℤ (2 * d) (neighborhoodPointComplementPairMap V 0) c =
            standardComplexLocalClass ℤ d →
          relativeHomologyMap ℤ (2 * d)
              (complexNeighborhoodPuncturedPairMapOf d V f (hf.mono hVU) hf_ne) c =
            standardComplexLocalClass ℤ d := by
  let f' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    A.mulVecLin.toContinuousLinearMap
  have hf'_apply (z : Fin d → ℂ) : f' z = A.mulVec z := rfl
  have hf'_inj : Function.Injective f' := fun x y hxy ↦
    A.mulVec_injective_of_det_ne_zero hA (by simpa only [← hf'_apply] using hxy)
  obtain ⟨W, hW, h0W, hline⟩ :=
    exists_open_straightLine_ne_zero d f f' hf0 hf' hf'_inj
  let V := U ∩ W
  have hV : IsOpen V := hU.inter hW
  have h0V : 0 ∈ V := ⟨h0U, h0W⟩
  have hlineV : ∀ (t : unitInterval) (z : Fin d → ℂ), z ∈ V → z ≠ 0 →
      A.mulVec z + (((t : ℝ) : ℂ) • (f z - A.mulVec z)) ≠ 0 := by
    intro t z hz hz0
    simpa only [hf'_apply] using hline t z hz.2 hz0
  have hfV : ContinuousOn f V := hf.mono Set.inter_subset_left
  have hf_neV : ∀ z, z ∈ V → z ≠ 0 → f z ≠ 0 := by
    intro z hz hz0
    simpa using hlineV (1 : unitInterval) z hz hz0
  refine ⟨V, Set.inter_subset_left, hf_neV, hV, h0V, ?_⟩
  intro c hc
  let H := complexStraightLineLocalPairHomotopy d A hA V f hfV hf_neV hlineV
  have hhom := H.relativeHomologyMap_apply_eq (R := ℤ) (2 * d) c
  calc
    relativeHomologyMap ℤ (2 * d)
        (complexNeighborhoodPuncturedPairMapOf d V f hfV hf_neV) c =
        relativeHomologyMap ℤ (2 * d)
          (neighborhoodPointComplementPairMap V 0 ≫
            complexMatrixPuncturedPairMap d A hA) c := hhom.symm
    _ = relativeHomologyMap ℤ (2 * d) (complexMatrixPuncturedPairMap d A hA)
        (relativeHomologyMap ℤ (2 * d) (neighborhoodPointComplementPairMap V 0) c) := by
          rw [relativeHomologyMap_comp]
          rfl
    _ = relativeHomologyMap ℤ (2 * d) (complexMatrixPuncturedPairMap d A hA)
        (standardComplexLocalClass ℤ d) := by rw [hc]
    _ = standardComplexLocalClass ℤ d :=
      complexMatrix_preserves_integral_standardComplexLocalClass d A hA

/-- Point excision promotes a homotopy defined on any neighborhood of the origin to equality of
the induced maps on ambient integral relative homology. -/
theorem integral_relativeHomologyMap_eq_of_neighborhood_pairHomotopy
    {Y : TopPair} (d n : ℕ) (F G : puncturedPair ℂ d ⟶ Y)
    (U : Set (Fin d → ℂ)) (hU : IsOpen U) (h0U : (0 : Fin d → ℂ) ∈ U)
    (H : TopPair.Homotopy
      (neighborhoodPointComplementPairMap U 0 ≫ F)
      (neighborhoodPointComplementPairMap U 0 ≫ G)) :
    relativeHomologyMap ℤ n F = relativeHomologyMap ℤ n G := by
  ext a
  obtain ⟨b, rfl⟩ :=
    (neighborhood_excision_bijective U (0 : Fin d → ℂ) hU h0U n).2 a
  have h := H.relativeHomologyMap_apply_eq (R := ℤ) n b
  simpa only [relativeHomologyMap_comp, LinearMap.comp_apply] using h

/-- A continuous self-map of `ℂ^d` whose only zero is the origin, and whose complex derivative
there is invertible, acts as the identity on the integral standard local class. -/
theorem complexDifferentiable_preserves_integral_standardComplexLocalClass
    (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (f : (Fin d → ℂ) → (Fin d → ℂ)) (hf : Continuous f)
    (hf0 : f 0 = 0) (hf_ne : ∀ z, z ≠ 0 → f z ≠ 0)
    (hf' : HasFDerivAt f
      (A.mulVecLin.toContinuousLinearMap : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0) :
    relativeHomologyMap ℤ (2 * d) (complexPuncturedPairMapOf d f hf hf_ne)
        (standardComplexLocalClass ℤ d) =
      standardComplexLocalClass ℤ d := by
  let f' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    A.mulVecLin.toContinuousLinearMap
  have hf'_apply (z : Fin d → ℂ) : f' z = A.mulVec z := rfl
  have hf'_inj : Function.Injective f' := fun x y hxy ↦
    A.mulVec_injective_of_det_ne_zero hA (by simpa only [← hf'_apply] using hxy)
  obtain ⟨U, hU, h0U, hline⟩ :=
    exists_open_straightLine_ne_zero d f f' hf0 hf' hf'_inj
  have hline' : ∀ (t : unitInterval) (z : Fin d → ℂ), z ∈ U → z ≠ 0 →
      A.mulVec z + (((t : ℝ) : ℂ) • (f z - A.mulVec z)) ≠ 0 := by
    simpa only [hf'_apply] using hline
  let H := complexStraightLineNeighborhoodPairHomotopy d A hA f hf hf_ne U hline'
  have hmaps := integral_relativeHomologyMap_eq_of_neighborhood_pairHomotopy d (2 * d)
    (complexMatrixPuncturedPairMap d A hA)
    (complexPuncturedPairMapOf d f hf hf_ne) U hU h0U H
  rw [← hmaps]
  exact complexMatrix_preserves_integral_standardComplexLocalClass d A hA



/-- On `ℂ^N`, the complement of an open ball carries a class which restricts at every point `q`
of the ball to the translate of `standardComplexLocalClass` by `q`. -/
lemma complexBall_localClass (N : ℕ) (p : Fin N → ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ ν : RelativeHomology ℤ
        (TopPair.ofSubset (X := TopCat.of (Fin N → ℂ)) (Metric.ball p r)ᶜ) (2 * N),
      ∀ (q : Fin N → ℂ) (hq : q ∈ Metric.ball p r),
        relativeHomologyMap ℤ (2 * N)
          (supportInclusionPairMap (TopCat.of (Fin N → ℂ))
            (Set.singleton_subset_iff.mpr hq)) ν =
        relativeHomologyMap ℤ (2 * N)
          (TopPair.ofSubsetHom
            (X := TopCat.of (Fin N → ℂ)) (Y := TopCat.of (Fin N → ℂ))
            (A := ({0}ᶜ : Set (Fin N → ℂ))) (B := ({q}ᶜ : Set (Fin N → ℂ)))
            (TopCat.ofHom ⟨fun w => w + q, by fun_prop⟩)
            (fun w hw h => hw (by simpa using h)))
          (standardComplexLocalClass ℤ N) := by
  classical
  let Xc := TopCat.of (Fin N → ℂ)
  let B : Set (Fin N → ℂ) := Metric.ball p r
  have hpB : p ∈ B := Metric.mem_ball_self hr
  have hconv : Convex ℝ B := convex_ball p r
  have hstar : StarConvex ℝ p B := hconv.starConvex hpB
  have hbdd : Bornology.IsBounded B := Metric.isBounded_ball
  let ιp : TopPair.ofSubset (X := Xc) Bᶜ ⟶ TopPair.ofSubset (X := Xc) ({p}ᶜ : Set (Fin N → ℂ)) :=
    TopPair.ofSubsetHom (𝟙 Xc) (fun a ha hp' => ha (by
      have : (a : Fin N → ℂ) = p := by simpa using hp'
      rw [this]; exact hpB))
  have hTC := TauCeti.isIso_singularHomologyMap_compl_of_starConvex (ModuleCat.of ℤ ℤ)
    hstar hpB hbdd (2 * N)
  have hf : TopPair.ofSubsetMap (𝟙 Xc) (B := Bᶜ) (B' := ({p}ᶜ : Set (Fin N → ℂ)))
      (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hpB)) = ιp := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext a; exact Subtype.ext (TopPair.ofSubsetMap_snd_apply (𝟙 Xc) _ a)
    · ext a; exact TopPair.ofSubsetMap_fst_apply (𝟙 Xc) _ a
  rw [hf] at hTC
  have hmap : (relativeHomologyFunctor ℤ (2 * N)).map ιp =
      (relativeHomologyTauCetiIso ℤ _ (2 * N)).hom ≫
        TopPair.singularHomologyMap ιp (ModuleCat.of ℤ ℤ) (2 * N) ≫
          (relativeHomologyTauCetiIso ℤ _ (2 * N)).inv := by
    rw [← Category.assoc, ← relativeHomologyTauCetiIso_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hiso : IsIso ((relativeHomologyFunctor ℤ (2 * N)).map ιp) := by
    rw [hmap]; infer_instance
  have hBij : Function.Bijective (relativeHomologyMap ℤ (2 * N) ιp) :=
    (ConcreteCategory.isIso_iff_bijective _).mp hiso
  let τp : puncturedPair ℂ N ⟶ pointComplementPair p :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => w + p, by fun_prop⟩)
      (fun w hw h => hw (by simpa using h))
  let u := standardComplexLocalClass ℤ N
  let ν : RelativeHomology ℤ (TopPair.ofSubset (X := Xc) Bᶜ) (2 * N) :=
    Function.invFun (relativeHomologyMap ℤ (2 * N) ιp)
      (relativeHomologyMap ℤ (2 * N) τp u)
  have hν : relativeHomologyMap ℤ (2 * N) ιp ν =
      relativeHomologyMap ℤ (2 * N) τp u :=
    Function.invFun_eq (hBij.surjective _)
  refine ⟨ν, fun q hq => ?_⟩
  let ιq : TopPair.ofSubset (X := Xc) Bᶜ ⟶
      TopPair.ofSubset (X := Xc) ({q}ᶜ : Set (Fin N → ℂ)) :=
    supportInclusionPairMap Xc (Set.singleton_subset_iff.mpr hq)
  let g₀ : Xc ⟶ Xc := TopCat.ofHom (ContinuousMap.id ↑Xc)
  let gp : Xc ⟶ Xc := TopCat.ofHom ⟨fun w => w + p, by fun_prop⟩
  let gd : Xc ⟶ Xc := TopCat.ofHom ⟨fun w => w + (q - p), by fun_prop⟩
  let gq : Xc ⟶ Xc := TopCat.ofHom ⟨fun w => w + q, by fun_prop⟩
  have hPunct : Set.MapsTo gp ({0}ᶜ : Set (Fin N → ℂ)) ({p}ᶜ : Set (Fin N → ℂ)) := by
    intro w hw h
    apply hw
    rw [eq_sub_of_add_eq h]
    simp
  have hTrans : Set.MapsTo gd ({p}ᶜ : Set (Fin N → ℂ)) ({q}ᶜ : Set (Fin N → ℂ)) := by
    intro w hw h
    apply hw
    rw [eq_sub_of_add_eq h]
    simp
  have hQ : Set.MapsTo gq ({0}ᶜ : Set (Fin N → ℂ)) ({q}ᶜ : Set (Fin N → ℂ)) := by
    intro w hw h
    apply hw
    rw [eq_sub_of_add_eq h]
    simp
  have hcompg : gp ≫ gd = gq := by
    ext w i
    simp only [gp, gd, gq, TopCat.comp_app, TopCat.hom_ofHom, ContinuousMap.coe_mk,
      Pi.add_apply, Pi.sub_apply]
    ring
  let τpM : puncturedPair ℂ N ⟶ pointComplementPair p := TopPair.ofSubsetMap gp hPunct
  let transM : pointComplementPair p ⟶ pointComplementPair q := TopPair.ofSubsetMap gd hTrans
  let τqM : puncturedPair ℂ N ⟶ pointComplementPair q := TopPair.ofSubsetMap gq hQ
  have hτp : τpM = τp := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext a; exact Subtype.ext (TopPair.ofSubsetMap_snd_apply gp hPunct a)
    · ext a; exact TopPair.ofSubsetMap_fst_apply gp hPunct a
  have htrans : transM = TopPair.ofSubsetHom gd hTrans := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext a; exact Subtype.ext (TopPair.ofSubsetMap_snd_apply gd hTrans a)
    · ext a; exact TopPair.ofSubsetMap_fst_apply gd hTrans a
  have hτq : τqM =
      TopPair.ofSubsetHom (X := Xc) (Y := Xc)
        (A := ({0}ᶜ : Set (Fin N → ℂ))) (B := ({q}ᶜ : Set (Fin N → ℂ))) gq hQ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext a; exact Subtype.ext (TopPair.ofSubsetMap_snd_apply gq hQ a)
    · ext a; exact TopPair.ofSubsetMap_fst_apply gq hQ a
  have hcompτ : τp ≫ TopPair.ofSubsetHom gd hTrans =
      TopPair.ofSubsetHom (X := Xc) (Y := Xc)
        (A := ({0}ᶜ : Set (Fin N → ℂ))) (B := ({q}ᶜ : Set (Fin N → ℂ))) gq hQ := by
    rw [← hτp, ← htrans, ← hτq]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hPunct hTrans hQ hcompg
  let F : g₀.hom.Homotopy gd.hom :=
    { toFun := fun s => s.2 + (s.1 : ℝ) • (q - p)
      continuous_toFun := by fun_prop
      map_zero_left := fun w => by
        change w + (0 : ℝ) • (q - p) = w
        simp
      map_one_left := fun w => by
        change w + (1 : ℝ) • (q - p) = w + (q - p)
        simp }
  have hF : ∀ (τ : unitInterval) (x : ↑Xc), x ∈ Bᶜ → F (τ, x) ∈ ({q}ᶜ : Set ↑Xc) := by
    intro τ x hx
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hEq
    apply hx
    have hwEq : x = (1 - (τ : ℝ)) • q + (τ : ℝ) • p :=
      add_right_cancel (b := (τ : ℝ) • (q - p)) <| by
        have hsum : (1 - (τ : ℝ)) • q + (τ : ℝ) • q = q := by
          rw [← add_smul, sub_add_cancel, one_smul]
        have hcancel : (τ : ℝ) • p + ((τ : ℝ) • q - (τ : ℝ) • p) = (τ : ℝ) • q := by
          rw [add_comm]
          exact sub_add_cancel _ _
        calc
          x + (τ : ℝ) • (q - p) = q := hEq
          _ = (1 - (τ : ℝ)) • q + (τ : ℝ) • q := hsum.symm
          _ = (1 - (τ : ℝ)) • q + ((τ : ℝ) • p + ((τ : ℝ) • q - (τ : ℝ) • p)) := by
            rw [hcancel]
          _ = (1 - (τ : ℝ)) • q + (τ : ℝ) • p + ((τ : ℝ) • q - (τ : ℝ) • p) := by
            rw [add_assoc]
          _ = (1 - (τ : ℝ)) • q + (τ : ℝ) • p + (τ : ℝ) • (q - p) := by rw [smul_sub]
    rw [hwEq]
    exact (convex_iff_add_mem.mp hconv) hq hpB
      (sub_nonneg.mpr τ.2.2) τ.2.1 (sub_add_cancel _ _)
  have hOne : Set.MapsTo gd Bᶜ ({q}ᶜ : Set ↑Xc) :=
    fun x hx => F.apply_one x ▸ hF 1 x hx
  let m₀ := TopPair.ofSubsetMap g₀ (fun x hx => F.apply_zero x ▸ hF 0 x hx)
  let m₁ := TopPair.ofSubsetMap gd hOne
  have hhom := TopPair.Homotopy.relativeHomologyMap_apply_eq
    (TopPair.ofSubsetHomotopy (B := Bᶜ) (B' := ({q}ᶜ : Set ↑Xc)) F hF) (2 * N) ν
  have hm₀ : m₀ = ιq := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext a; exact Subtype.ext (TopPair.ofSubsetMap_snd_apply g₀ _ a)
    · ext a; exact TopPair.ofSubsetMap_fst_apply g₀ _ a
  have hm₁ : m₁ = ιp ≫ TopPair.ofSubsetHom gd hTrans := by
    have hId : Set.MapsTo (⇑(ConcreteCategory.hom (𝟙 Xc))) Bᶜ ({p}ᶜ : Set (Fin N → ℂ)) := by
      intro x hx hp'
      apply hx
      have : x = p := by simpa using hp'
      rw [this]
      exact hpB
    have hcompMap :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hId hTrans hOne (Category.id_comp gd)
    have hIdPair : TopPair.ofSubsetMap (𝟙 Xc) hId = ιp := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext a; exact Subtype.ext (TopPair.ofSubsetMap_snd_apply (𝟙 Xc) hId a)
      · ext a; exact TopPair.ofSubsetMap_fst_apply (𝟙 Xc) hId a
    calc
      m₁ = TopPair.ofSubsetMap gd hOne := rfl
      _ = TopPair.ofSubsetMap (𝟙 Xc) hId ≫ TopPair.ofSubsetMap gd hTrans := hcompMap.symm
      _ = TopPair.ofSubsetMap (𝟙 Xc) hId ≫ transM := rfl
      _ = ιp ≫ transM := congrArg (fun f => f ≫ transM) hIdPair
      _ = ιp ≫ TopPair.ofSubsetHom gd hTrans := congrArg (fun g => ιp ≫ g) htrans
  calc
    relativeHomologyMap ℤ (2 * N) ιq ν
      = relativeHomologyMap ℤ (2 * N) m₀ ν := by rw [hm₀]
    _ = relativeHomologyMap ℤ (2 * N) m₁ ν := hhom
    _ = relativeHomologyMap ℤ (2 * N) (ιp ≫ TopPair.ofSubsetHom gd hTrans) ν := by rw [hm₁]
    _ = relativeHomologyMap ℤ (2 * N) (TopPair.ofSubsetHom gd hTrans)
        (relativeHomologyMap ℤ (2 * N) ιp ν) := by
      simp only [relativeHomologyMap_comp, LinearMap.comp_apply]
    _ = relativeHomologyMap ℤ (2 * N) (TopPair.ofSubsetHom gd hTrans)
        (relativeHomologyMap ℤ (2 * N) τp u) := by rw [hν]
    _ = relativeHomologyMap ℤ (2 * N) (τp ≫ TopPair.ofSubsetHom gd hTrans) u := by
      simp only [relativeHomologyMap_comp, LinearMap.comp_apply]
    _ = relativeHomologyMap ℤ (2 * N)
        (TopPair.ofSubsetHom (X := Xc) (Y := Xc)
          (A := ({0}ᶜ : Set (Fin N → ℂ))) (B := ({q}ᶜ : Set (Fin N → ℂ))) gq hQ) u := by
      rw [hcompτ]




end HodgeAtoms
