module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The projections of the pairwise fibre-product atlas `P i j = A i ×_S A j` are
open immersions: the universal property `huniv` identifies `P i j` with the scheme
pullback of `ι i` and `ι j`, and each projection is the base change of an open
immersion. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_open_projections_open"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenProjectionsOpen
    (S : Scheme.{u})
    (K : Type u) (A : K → Scheme.{u}) (ι : ∀ k, A k ⟶ S)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (P : K → K → Scheme.{u}) (πi : ∀ i j, P i j ⟶ A i) (πj : ∀ i j, P i j ⟶ A j)
    (hfac : ∀ i j, πi i j ≫ ι i = πj i j ≫ ι j)
    (huniv : ∀ i j (T : Scheme.{u}) (ti : T ⟶ A i) (tj : T ⟶ A j),
      ti ≫ ι i = tj ≫ ι j →
      ∃! u : T ⟶ P i j, u ≫ πi i j = ti ∧ u ≫ πj i j = tj) :
    ∀ i j, IsOpenImmersion (πi i j) ∧ IsOpenImmersion (πj i j) := by
  intro i j
  -- The comparison map to the scheme pullback and its inverse from `huniv`.
  obtain ⟨inv, hinv, -⟩ := huniv i j (pullback (ι i) (ι j)) (pullback.fst (ι i) (ι j))
    (pullback.snd (ι i) (ι j)) (pullback.condition (f := ι i) (g := ι j))
  obtain ⟨u₀, -, huniq⟩ := huniv i j (P i j) (πi i j) (πj i j) (hfac i j)
  have hhom_inv : pullback.lift (πi i j) (πj i j) (hfac i j) ≫ inv = 𝟙 (P i j) := by
    apply (huniq _ ⟨by rw [Category.assoc, hinv.1, pullback.lift_fst],
      by rw [Category.assoc, hinv.2, pullback.lift_snd]⟩).trans
    exact (huniq _ ⟨Category.id_comp _, Category.id_comp _⟩).symm
  have hinv_hom : inv ≫ pullback.lift (πi i j) (πj i j) (hfac i j) =
      𝟙 (pullback (ι i) (ι j)) := by
    apply pullback.hom_ext <;> simp [hinv.1, hinv.2]
  haveI : IsIso (pullback.lift (πi i j) (πj i j) (hfac i j)) :=
    ⟨⟨inv, hhom_inv, hinv_hom⟩⟩
  haveI := hιopen i
  haveI := hιopen j
  constructor
  · rw [← pullback.lift_fst (πi i j) (πj i j) (hfac i j)]
    infer_instance
  · rw [← pullback.lift_snd (πi i j) (πj i j) (hfac i j)]
    infer_instance

end HodgeAtoms.Stack
