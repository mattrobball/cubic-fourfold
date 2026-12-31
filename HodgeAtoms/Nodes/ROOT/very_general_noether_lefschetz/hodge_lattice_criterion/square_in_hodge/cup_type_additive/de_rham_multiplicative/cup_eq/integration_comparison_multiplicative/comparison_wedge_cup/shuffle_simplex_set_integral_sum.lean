module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import TauCeti.Geometry.Convex.FullSimplex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_simplex_volume_preserving
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_simplex_ae_partition
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.Basic

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- Unsigned integration over the shuffle subdivision: the sum over lattice paths of
the integrals of `F` composed with the pair of ambient simplex maps over the full
`(p + q)`-simplex equals the integral of `F` over the product of the full simplices.
Each path map is volume preserving, and almost every point of the product lies in the
image of exactly one path. -/
@[blueprint "HodgeAtoms.shuffleSimplex_setIntegral_sum"]
theorem shuffleSimplex_setIntegral_sum {p q : ℕ}
    (F : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℂ)
    (hF : MeasureTheory.IntegrableOn F
      (TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q) MeasureTheory.volume) :
    letI : Fintype {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
    (∑ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      ∫ z in TauCeti.fullSimplex (p + q),
        F (TauCeti.simplexMapAmbient x.val.1 z,
          TauCeti.simplexMapAmbient x.val.2 z)) =
      ∫ y in TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q, F y := by
  letI : Fintype {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
      ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
  show (∑ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      ∫ z in TauCeti.fullSimplex (p + q),
        F (TauCeti.simplexMapAmbient x.val.1 z,
          TauCeti.simplexMapAmbient x.val.2 z)) =
      ∫ y in TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q, F y
  -- The volume-preserving linear equivalence of each path.
  have hex : ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      ∃ L : EuclideanSpace ℝ (Fin (p + q)) ≃ₗ[ℝ]
          (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
        (∀ z, L z = (TauCeti.simplexMapAmbient x.val.1 z,
          TauCeti.simplexMapAmbient x.val.2 z)) ∧
        MeasureTheory.MeasurePreserving L MeasureTheory.volume MeasureTheory.volume :=
    fun x => shuffleSimplex_volumePreserving x
  choose L hL hMP using hex
  have hfun : ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      (fun z : EuclideanSpace ℝ (Fin (p + q)) =>
        (TauCeti.simplexMapAmbient x.val.1 z,
          TauCeti.simplexMapAmbient x.val.2 z)) = ⇑(L x) :=
    fun x => funext fun z => (hL x z).symm
  have hcont : ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      Continuous (fun z : EuclideanSpace ℝ (Fin (p + q)) =>
        (TauCeti.simplexMapAmbient x.val.1 z,
          TauCeti.simplexMapAmbient x.val.2 z)) := by
    intro x
    rw [hfun x]
    exact LinearMap.continuous_of_finiteDimensional (L x).toLinearMap
  have hemb : ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      MeasurableEmbedding (fun z : EuclideanSpace ℝ (Fin (p + q)) =>
        (TauCeti.simplexMapAmbient x.val.1 z,
          TauCeti.simplexMapAmbient x.val.2 z)) := by
    intro x
    rw [hfun x]
    apply Continuous.measurableEmbedding
    · exact LinearMap.continuous_of_finiteDimensional (L x).toLinearMap
    · exact (L x).injective
  have hembL : ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      MeasurableEmbedding ⇑(L x) := by
    intro x
    rw [← hfun x]
    exact hemb x
  -- Each path image lies in the product of full simplices and is measurable.
  have hsub : ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      (fun z : EuclideanSpace ℝ (Fin (p + q)) =>
          (TauCeti.simplexMapAmbient x.val.1 z,
            TauCeti.simplexMapAmbient x.val.2 z)) ''
          TauCeti.fullSimplex (p + q) ⊆
        TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q := by
    intro x y hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨TauCeti.mapsTo_simplexMapAmbient x.val.1 hz,
      TauCeti.mapsTo_simplexMapAmbient x.val.2 hz⟩
  have hmeas : ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      MeasurableSet ((fun z : EuclideanSpace ℝ (Fin (p + q)) =>
          (TauCeti.simplexMapAmbient x.val.1 z,
            TauCeti.simplexMapAmbient x.val.2 z)) ''
          TauCeti.fullSimplex (p + q)) :=
    fun x => ((TauCeti.isCompact_fullSimplex (p + q)).image (hcont x)).isClosed.measurableSet
  -- Change of variables on one path.
  have hterm : ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      (∫ z in TauCeti.fullSimplex (p + q),
          F (TauCeti.simplexMapAmbient x.val.1 z,
            TauCeti.simplexMapAmbient x.val.2 z)) =
        ∫ y in (fun z : EuclideanSpace ℝ (Fin (p + q)) =>
            (TauCeti.simplexMapAmbient x.val.1 z,
              TauCeti.simplexMapAmbient x.val.2 z)) ''
            TauCeti.fullSimplex (p + q), F y := by
    intro x
    have h := (hMP x).setIntegral_image_emb (hembL x) F (TauCeti.fullSimplex (p + q))
    rw [← hfun x] at h
    exact h.symm
  have hterm2 : ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      (∫ z in TauCeti.fullSimplex (p + q),
          F (TauCeti.simplexMapAmbient x.val.1 z,
            TauCeti.simplexMapAmbient x.val.2 z)) =
        ∫ y in TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q,
          ((fun z : EuclideanSpace ℝ (Fin (p + q)) =>
            (TauCeti.simplexMapAmbient x.val.1 z,
              TauCeti.simplexMapAmbient x.val.2 z)) ''
            TauCeti.fullSimplex (p + q)).indicator F y := by
    intro x
    rw [hterm x, MeasureTheory.setIntegral_indicator (hmeas x),
      Set.inter_eq_right.mpr (hsub x)]
  have hintInd : ∀ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      MeasureTheory.Integrable
        (((fun z : EuclideanSpace ℝ (Fin (p + q)) =>
            (TauCeti.simplexMapAmbient x.val.1 z,
              TauCeti.simplexMapAmbient x.val.2 z)) ''
            TauCeti.fullSimplex (p + q)).indicator F)
        (MeasureTheory.volume.restrict
          (TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q)) := by
    intro x
    exact ((hF.mono_set (hsub x)).mono_measure
      MeasureTheory.Measure.restrict_le_self).integrable_indicator (hmeas x)
  -- Almost everywhere exactly one indicator is nonzero.
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)
        ∂MeasureTheory.volume.restrict
          (TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q),
      (∑ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        ((fun z : EuclideanSpace ℝ (Fin (p + q)) =>
            (TauCeti.simplexMapAmbient x.val.1 z,
              TauCeti.simplexMapAmbient x.val.2 z)) ''
            TauCeti.fullSimplex (p + q)).indicator F y) = F y := by
    filter_upwards [shuffleSimplex_ae_partition p q] with y hy
    obtain ⟨x0, hx0mem, hx0uniq⟩ := hy
    rw [Finset.sum_eq_single x0
      (fun b _ hbne => Set.indicator_of_notMem
        (fun hbmem => hbne (hx0uniq b hbmem)) F)
      (fun hnot => absurd (Finset.mem_univ x0) hnot)]
    exact Set.indicator_of_mem hx0mem F
  calc (∑ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        ∫ z in TauCeti.fullSimplex (p + q),
          F (TauCeti.simplexMapAmbient x.val.1 z,
            TauCeti.simplexMapAmbient x.val.2 z))
      = ∑ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        ∫ y in TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q,
          ((fun z : EuclideanSpace ℝ (Fin (p + q)) =>
            (TauCeti.simplexMapAmbient x.val.1 z,
              TauCeti.simplexMapAmbient x.val.2 z)) ''
            TauCeti.fullSimplex (p + q)).indicator F y :=
      Finset.sum_congr rfl fun x _ => hterm2 x
    _ = ∫ y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
          (∑ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
            ∀ i, (y.1 i).val + (y.2 i).val = i.val},
          ((fun z : EuclideanSpace ℝ (Fin (p + q)) =>
              (TauCeti.simplexMapAmbient x.val.1 z,
                TauCeti.simplexMapAmbient x.val.2 z)) ''
              TauCeti.fullSimplex (p + q)).indicator F y)
          ∂MeasureTheory.volume.restrict
            (TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q) := by
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun x _ => hintInd x)]
    _ = ∫ y in TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q, F y :=
      MeasureTheory.integral_congr_ae hae

end HodgeAtoms
