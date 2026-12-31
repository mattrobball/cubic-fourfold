module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.slice
import SymplecticGeometry.AlgebraicTopology.Cohomology.Local.Restrict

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

/-- **Absolute images agree when test-slice pullbacks agree, for two presentations of the
support.** In the setting of `orientedTubeThomPoincareDual_slice_eq_of_forall_testSlice`,
with an independent set `S` equal to the range of `f` and an independent degree `r` equal
to the rank of `P`, relative classes `a` on the complement of `S` and `b` on the complement
of the range, both in degree `r`, whose pullbacks along the same test maps agree pointwise,
have equal absolute images. -/
@[blueprint "oriented_tube_thom_poincare_dual_slice_absolute"]
theorem orientedTubeThomPoincareDual_sliceAbsolute_eq
    (f : TauCeti.SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (hf : IsClosed (Set.range ⇑f))
    (g : Z → Q → X) (hg : ∀ x, Continuous (g x)) (hg0 : ∀ x, g x 0 = f x)
    (hgf : ∀ x v, g x v ∈ Set.range ⇑f → v = 0)
    (A : Z → Q →L[ℝ] V) (hAderiv : ∀ x, HasMFDerivAt 𝓘(ℝ, Q) J (g x) 0 (A x))
    (m : ∀ x, Q ≃L[ℝ] f.isImmersion.NormalSpace x hn)
    (hm : ∀ x v, f.isImmersion.normalClassL x hn (A x v) = m x v)
    {S : Set X} (hS : S = Set.range ⇑f) {r : ℕ} (hr : r = Module.finrank ℝ P)
    (a : (TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularCohomology
      R k M r)
    (b : (TopPair.ofSubset (X := TopCat.of X) (Set.range ⇑f)ᶜ).singularCohomology
      R k M r)
    (hpull : ∀ x,
      TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (X := TopCat.of Q) (Y := TopCat.of X)
            (TopCat.ofHom ⟨g x, hg x⟩)
            (B := {0}ᶜ) (B' := Sᶜ)
            fun v hv ↦ (Set.mem_compl_iff _ _).2
              (fun hmem ↦ (Set.mem_compl_singleton_iff.1 hv)
                (hgf x v (by rw [← hS]; exact hmem)))) _
          a =
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (X := TopCat.of Q) (Y := TopCat.of X)
            (TopCat.ofHom ⟨g x, hg x⟩)
            (B := {0}ᶜ) (B' := (Set.range ⇑f)ᶜ)
            fun v hv ↦ (Set.mem_compl_iff _ _).2
              (fun hmem ↦ (Set.mem_compl_singleton_iff.1 hv) (hgf x v hmem))) _
          b) :
    (TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularCohomologyπ R k M r a =
      (TopPair.ofSubset (X := TopCat.of X) (Set.range ⇑f)ᶜ).singularCohomologyπ R k M r b := by
  subst hS
  subst hr
  have hab : a = b :=
    orientedTubeThomPoincareDual_slice_eq_of_forall_testSlice f hn hdim hf g hg hg0 hgf A
      hAderiv m hm a b hpull
  exact congrArg
    (fun y ↦ (TopPair.ofSubset (X := TopCat.of X) (Set.range ⇑f)ᶜ).singularCohomologyπ
      R k M (Module.finrank ℝ P) y) hab

end HodgeAtoms
