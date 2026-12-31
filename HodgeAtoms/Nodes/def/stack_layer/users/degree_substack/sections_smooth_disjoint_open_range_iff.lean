module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleClassFacet
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.EtaleSectionComplement

/-! # The smooth disjoint locus of sections, as an open of the base -/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- For sections of a separated flat locally finitely presented family, the open of the base
where the sections stay smooth and disjoint after base change: after any base change, the base
map lands in this open exactly when the pulled-back sections are pairwise disjoint and lie in
the smooth locus. -/
@[blueprint "def.stack_layer.users.degree_substack.sections_smooth_disjoint_open_range_iff"]
theorem sections_smooth_disjoint_open_range_iff
    {T C : Scheme.{u}} (π : C ⟶ T) [IsSeparated π] [LocallyOfFinitePresentation π] [Flat π]
    (n : ℕ) (σ : Fin n → (T ⟶ C)) (hσ : ∀ i, σ i ≫ π = 𝟙 T) :
    ∃ U : T.Opens, ∀ {T' : Scheme.{u}} (φ : T' ⟶ T)
      (σ' : Fin n → (T' ⟶ pullback π φ)),
      (∀ i, σ' i ≫ pullback.fst π φ = φ ≫ σ i) →
      (∀ i, σ' i ≫ pullback.snd π φ = 𝟙 T') →
      (Set.range φ ⊆ U ↔
        (Pairwise fun i j ↦ Disjoint (Set.range (σ' i)) (Set.range (σ' j))) ∧
        ∀ i, Set.range (σ' i) ⊆ (pullback.snd π φ).smoothLocus) := by
  classical
  -- The image of a section of a separated morphism is closed.
  have hclosed : ∀ j, IsClosed (Set.range (σ j)) := by
    intro j
    haveI : IsClosedImmersion (σ j) :=
      Stacks.AlgebraicGeometry.isClosedImmersion_section π (σ j) (hσ j)
    exact (IsClosedImmersion.isClosedEmbedding (σ j)).isClosed_range
  refine ⟨⟨(⋂ i, (σ i) ⁻¹' (π.smoothLocus : Set C)) ∩
      ⋂ ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2},
        ((σ ij.val.1) ⁻¹' Set.range (σ ij.val.2))ᶜ, ?_⟩, ?_⟩
  · apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun i ↦ π.smoothLocus.isOpen.preimage (σ i).continuous
    · exact isOpen_iInter_of_finite fun ij ↦
        (hclosed ij.val.2).isOpen_compl.preimage (σ ij.val.1).continuous
  · intro T' φ σ' hfst hsnd
    -- The section square for `σ' j` is a pullback square.
    have hsec : ∀ j, IsPullback (σ' j) φ (pullback.fst π φ) (σ j) := by
      intro j
      refine IsPullback.of_right ?_ (hfst j) (IsPullback.of_hasPullback π φ).flip
      rw [hsnd j, hσ j]
      exact IsPullback.id_horiz φ
    have hrange : ∀ j, Set.range (σ' j) =
        (pullback.fst π φ) ⁻¹' Set.range (σ j) :=
      fun j ↦ Stacks.Chow.range_eq_preimage_range_of_isPullback (hsec j)
    -- The smooth locus of the base change is the preimage of the smooth locus.
    have hsmooth : (pullback.snd π φ).smoothLocus =
        (pullback.fst π φ) ⁻¹ᵁ π.smoothLocus :=
      Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
        (IsPullback.of_hasPullback π φ) (Or.inl inferInstance)
    -- The first projection equation, pointwise.
    have hfst' : ∀ i t', (pullback.fst π φ) (σ' i t') = σ i (φ t') := by
      intro i t'
      have h := congrArg (fun k : T' ⟶ C ↦ k t') (hfst i)
      simpa only [Scheme.Hom.comp_apply] using h
    -- Smoothness of `σ' i` is landing of `φ` in the `i`-th smooth preimage.
    have hsm : ∀ i, Set.range (σ' i) ⊆ (pullback.snd π φ).smoothLocus ↔
        Set.range φ ⊆ (σ i) ⁻¹' (π.smoothLocus : Set C) := by
      intro i
      rw [hsmooth]
      constructor
      · intro h y hy
        obtain ⟨t', rfl⟩ := hy
        show σ i (φ t') ∈ π.smoothLocus
        rw [← hfst' i t']
        exact h ⟨t', rfl⟩
      · intro h y hy
        obtain ⟨t', rfl⟩ := hy
        show (pullback.fst π φ) (σ' i t') ∈ π.smoothLocus
        rw [hfst' i t']
        exact h ⟨t', rfl⟩
    -- Disjointness of `σ' i` and `σ' j` is landing of `φ` outside the `(i, j)` bad locus.
    have hdisj : ∀ i j, i ≠ j →
        (Disjoint (Set.range (σ' i)) (Set.range (σ' j)) ↔
          Set.range φ ⊆ ((σ i) ⁻¹' Set.range (σ j))ᶜ) := by
      intro i j _
      constructor
      · intro hdis y hy
        obtain ⟨t', rfl⟩ := hy
        show σ i (φ t') ∉ Set.range (σ j)
        intro hmem
        obtain ⟨s, hs⟩ := hmem
        have hmem' : σ' i t' ∈ Set.range (σ' j) := by
          rw [hrange j]
          show (pullback.fst π φ) (σ' i t') ∈ Set.range (σ j)
          rw [hfst' i t']
          exact ⟨s, hs⟩
        exact Set.disjoint_left.mp hdis ⟨t', rfl⟩ hmem'
      · intro hsub
        rw [Set.disjoint_left]
        intro y hyi hyj
        obtain ⟨t', rfl⟩ := hyi
        have h2 : (pullback.fst π φ) (σ' i t') ∈ Set.range (σ j) := by
          have htmp := hyj
          rw [hrange j] at htmp
          exact htmp
        rw [hfst' i t'] at h2
        exact hsub ⟨t', rfl⟩ h2
    constructor
    · intro hsub
      refine ⟨fun i j hij ↦ (hdisj i j hij).mpr ?_, fun i ↦ (hsm i).mpr ?_⟩
      · intro y hy
        have hyU := hsub hy
        exact Set.mem_iInter.mp hyU.2 ⟨(i, j), hij⟩
      · intro y hy
        have hyU := hsub hy
        exact Set.mem_iInter.mp hyU.1 i
    · rintro ⟨hdisj', hsm'⟩ y hy
      obtain ⟨t', rfl⟩ := hy
      refine Set.mem_inter (Set.mem_iInter.mpr ?_) (Set.mem_iInter.mpr ?_)
      · intro i
        exact (hsm i).mp (hsm' i) ⟨t', rfl⟩
      · intro ij
        exact (hdisj ij.val.1 ij.val.2 ij.property).mp
          (hdisj' ij.property) ⟨t', rfl⟩

end HodgeAtoms.Stack
