module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Slice
import SymplecticGeometry.AlgebraicTopology.Cohomology.Local.Restrict
import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized

public section

open Bundle CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

universe w

variable {E H G : Type*} {V P Z X Q : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ V G} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]
  {k : Type*} [CommRing k] {R M : ModuleCat.{w} k} [Module.Projective k R]
  [I.Boundaryless] [J.Boundaryless] [T2Space X] [SecondCountableTopology X]

/-- **A relative class is determined by arbitrary test slices.** Let `f` be a smooth embedding
with closed range and a finite-dimensional model space `P` for its normal bundle, and let `a`
and `b` be two classes in `H^r(X, X \ f(Z))`, where `r` is the rank of `P` and the coefficients
are `R, M` over `k` with `R` projective. For each `x` of `Z`, let `g_x : Q → X` be a continuous
test map from a fixed normed space `Q`, sending `0` to `f x` and no other point into the range
of `f`, differentiable at `0`, and such that the normal class of its derivative is given by a
linear isomorphism `m_x : Q ≃ ν_x`. If `a` and `b` have the same pullback along every such test
map, viewed as a map of pairs `(Q, Q \ 0) ⟶ (X, X \ f(Z))`, then `a = b`. -/
@[blueprint "oriented_tube_thom_poincare_dual_slice"]
theorem orientedTubeThomPoincareDual_slice_eq_of_forall_testSlice
    (f : TauCeti.SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (hf : IsClosed (Set.range ⇑f))
    (g : Z → Q → X) (hg : ∀ x, Continuous (g x)) (hg0 : ∀ x, g x 0 = f x)
    (hgf : ∀ x v, g x v ∈ Set.range ⇑f → v = 0)
    (A : Z → Q →L[ℝ] V) (hAderiv : ∀ x, HasMFDerivAt 𝓘(ℝ, Q) J (g x) 0 (A x))
    (m : ∀ x, Q ≃L[ℝ] f.isImmersion.NormalSpace x hn)
    (hm : ∀ x v, f.isImmersion.normalClassL x hn (A x v) = m x v)
    (a b : (TopPair.ofSubset (X := TopCat.of X) (Set.range ⇑f)ᶜ).singularCohomology
      R k M (Module.finrank ℝ P))
    (hpull : ∀ x,
      TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (X := TopCat.of Q) (Y := TopCat.of X)
            (TopCat.ofHom ⟨g x, hg x⟩)
            (B := {0}ᶜ) (B' := (Set.range ⇑f)ᶜ)
            fun v hv ↦ (Set.mem_compl_iff _ _).2
              (fun hmem ↦ (Set.mem_compl_singleton_iff.1 hv) (hgf x v hmem))) _
          a =
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (X := TopCat.of Q) (Y := TopCat.of X)
            (TopCat.ofHom ⟨g x, hg x⟩)
            (B := {0}ᶜ) (B' := (Set.range ⇑f)ᶜ)
            fun v hv ↦ (Set.mem_compl_iff _ _).2
              (fun hmem ↦ (Set.mem_compl_singleton_iff.1 hv) (hgf x v hmem))) _
          b) :
    a = b := by
  let := f.normalSpaceFiberBundle hn hdim
  obtain ⟨W, -, Φ, hΦ⟩ := f.exists_isNormalizedTube_subset (P := P) hdim isOpen_univ
    (Set.subset_univ _)
  have hΦn : f.IsNormalizedTube hn hdim Φ := hΦ
  -- The two classes have the same pullback along the normal slice of `Φ` at every point:
  -- both pullbacks along a test map agree by hypothesis, and the local-degree lemma
  -- (`singularCohomologyMap_slice_eq_of_hasFDerivAt`, with `B = univ`) reads each test
  -- pullback, restricted to `univ`, through the same isomorphism `m x`.
  have hslice_eq : ∀ x,
      TopPair.singularCohomologyMap (f.normalSlice hn hdim Φ hΦn.apply_zeroSection x) _ a =
        TopPair.singularCohomologyMap (f.normalSlice hn hdim Φ hΦn.apply_zeroSection x) _ b := by
    intro x
    have ha_slice := TauCeti.SmoothEmbedding.singularCohomologyMap_slice_eq_of_hasFDerivAt
      hΦn x (m x) (B := Set.univ) Filter.univ_mem (hg x).continuousOn (hg0 x)
      (fun v _ ↦ hgf x v) (hAderiv x) (hm x) a
    have hb_slice := TauCeti.SmoothEmbedding.singularCohomologyMap_slice_eq_of_hasFDerivAt
      hΦn x (m x) (B := Set.univ) Filter.univ_mem (hg x).continuousOn (hg0 x)
      (fun v _ ↦ hgf x v) (hAderiv x) (hm x) b
    have hcomp :
        (TopPair.ofSubsetMap (X := TopCat.of (Set.univ : Set Q)) (Y := TopCat.of Q)
            (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ))
            (B := {⟨0, Set.mem_univ 0⟩}ᶜ) (B' := {0}ᶜ)
            (fun _ hw h ↦ hw (Subtype.ext (Set.mem_singleton_iff.1 h)))) ≫
          (TopPair.ofSubsetMap (X := TopCat.of Q) (Y := TopCat.of X)
            (TopCat.ofHom ⟨g x, hg x⟩)
            (B := {0}ᶜ) (B' := (Set.range ⇑f)ᶜ)
            fun v hv ↦ (Set.mem_compl_iff _ _).2
              (fun hmem ↦ (Set.mem_compl_singleton_iff.1 hv) (hgf x v hmem))) =
          (TopPair.ofSubsetMap (X := TopCat.of (Set.univ : Set Q)) (Y := TopCat.of X)
            (TopCat.ofHom ⟨Set.univ.domRestrict (g x), (hg x).continuousOn.domRestrict⟩)
            (B := {⟨0, mem_of_mem_nhds Filter.univ_mem⟩}ᶜ) (B' := (Set.range ⇑f)ᶜ)
            (fun w hw h ↦ hw (Subtype.ext (hgf x w h)))) := by
      refine TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ ?_
      ext w
      simp
    have huniv :
        TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (X := TopCat.of (Set.univ : Set Q)) (Y := TopCat.of X)
              (TopCat.ofHom ⟨Set.univ.domRestrict (g x), (hg x).continuousOn.domRestrict⟩)
              (B := {⟨0, mem_of_mem_nhds Filter.univ_mem⟩}ᶜ) (B' := (Set.range ⇑f)ᶜ)
              (fun w hw h ↦ hw (Subtype.ext (hgf x w h)))) _ a =
          TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (X := TopCat.of (Set.univ : Set Q)) (Y := TopCat.of X)
              (TopCat.ofHom ⟨Set.univ.domRestrict (g x), (hg x).continuousOn.domRestrict⟩)
              (B := {⟨0, mem_of_mem_nhds Filter.univ_mem⟩}ᶜ) (B' := (Set.range ⇑f)ᶜ)
              (fun w hw h ↦ hw (Subtype.ext (hgf x w h)))) _ b := by
      have h := congrArg
        (fun y ↦ TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (X := TopCat.of (Set.univ : Set Q)) (Y := TopCat.of Q)
            (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ))
            (B := {⟨0, Set.mem_univ 0⟩}ᶜ) (B' := {0}ᶜ)
            (fun _ hw h ↦ hw (Subtype.ext (Set.mem_singleton_iff.1 h)))) _ y) (hpull x)
      rwa [← TopPair.singularCohomologyMap_comp_apply,
        ← TopPair.singularCohomologyMap_comp_apply, hcomp] at h
    exact TopPair.injective_singularCohomologyMap_ofSubsetMap_subtypeVal_univ_comp
      R k M (0 : Q) (m x).complZeroPairIso _ (ha_slice.symm.trans (huniv.trans hb_slice))
  -- Read `a` in the Thom pair of the normal bundle through the tube, and apply the slice
  -- criterion (`singularCohomologyMap_excisionMap_eq_iff_forall_normalSlice`) to both classes.
  have hu := (TopPair.singularCohomologyMapIso R k M
    (f.tubePairIso hn hdim Φ hΦn.apply_zeroSection) (Module.finrank ℝ P)).hom_inv_id_apply
      (TopPair.singularCohomologyMap
        (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (Set.range ⇑f)ᶜ) _ a)
  rw [TopPair.singularCohomologyMapIso_hom, TopPair.singularCohomologyMapIso_inv] at hu
  have hexc_a :
      TopPair.singularCohomologyMap
          (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (Set.range ⇑f)ᶜ) _ a =
        TopPair.singularCohomologyMap (f.tubePairIso hn hdim Φ hΦn.apply_zeroSection).inv _
          (TopPair.singularCohomologyMap (f.tubePairIso hn hdim Φ hΦn.apply_zeroSection).hom _
            (TopPair.singularCohomologyMap
              (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (Set.range ⇑f)ᶜ) _ a)) :=
    hu.symm
  have hiff_a := (f.singularCohomologyMap_excisionMap_eq_iff_forall_normalSlice hn hdim Φ
    hΦn.apply_zeroSection
    (TopPair.singularCohomologyMap (f.tubePairIso hn hdim Φ hΦn.apply_zeroSection).hom _
      (TopPair.singularCohomologyMap
        (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (Set.range ⇑f)ᶜ) _ a)) a)
  have hslice_a := hiff_a.mp hexc_a
  have hiff_b := (f.singularCohomologyMap_excisionMap_eq_iff_forall_normalSlice hn hdim Φ
    hΦn.apply_zeroSection
    (TopPair.singularCohomologyMap (f.tubePairIso hn hdim Φ hΦn.apply_zeroSection).hom _
      (TopPair.singularCohomologyMap
        (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (Set.range ⇑f)ᶜ) _ a)) b)
  have hexc_b :
      TopPair.singularCohomologyMap
          (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (Set.range ⇑f)ᶜ) _ b =
        TopPair.singularCohomologyMap (f.tubePairIso hn hdim Φ hΦn.apply_zeroSection).inv _
          (TopPair.singularCohomologyMap (f.tubePairIso hn hdim Φ hΦn.apply_zeroSection).hom _
            (TopPair.singularCohomologyMap
              (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (Set.range ⇑f)ᶜ) _ a)) :=
    hiff_b.mpr (fun x ↦ (hslice_eq x).symm.trans (hslice_a x))
  exact (TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset (R := R)
    (k := k) (M := M) (X := TopCat.of X) W.isOpen hf
    (TauCeti.SmoothEmbedding.range_subset_of_apply_zeroSection f hn hdim Φ
      hΦn.apply_zeroSection) (Module.finrank ℝ P) (hexc_b.trans hexc_a.symm)).symm

end HodgeAtoms
