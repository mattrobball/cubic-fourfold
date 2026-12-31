module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.SectionTupleScheme
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.FibrePowerBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.EtaleSectionDecomposition

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (sectionTupleScheme)

namespace HodgeAtoms.HilbertGraph

variable {Z S : Scheme.{u}} (π : Z ⟶ S) (n : ℕ)

/-- The open in the fiber power where each point is in the smooth locus and each
ordered pair of distinct coordinates avoids the relative diagonal. -/
@[no_expose] def markedOpen [LocallyOfFinitePresentation π] [IsSeparated π] :
    (sectionTupleScheme π (Fin n)).Opens := by
  let pr := WidePullback.π (fun _ : Fin n ↦ π)
  let Pairs := {ij : Fin n × Fin n // ij.1 ≠ ij.2}
  let pair (ij : Pairs) : sectionTupleScheme π (Fin n) ⟶ pullback π π :=
    pullback.lift (pr ij.val.1) (pr ij.val.2) (by simp [pr])
  refine ⟨(⋂ i, pr i ⁻¹' (π.smoothLocus : Set Z)) ∩
    (⋂ ij, pair ij ⁻¹' (Set.range (pullback.diagonal π))ᶜ), ?_⟩
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i ↦ π.smoothLocus.isOpen.preimage (pr i).continuous
  · exact isOpen_iInter_of_finite fun ij ↦
      (pullback.diagonal π).isClosedEmbedding.isClosed_range.isOpen_compl.preimage
        (pair ij).continuous

/-- Two sections have disjoint images iff their pair of first-projection components
avoids the range of the relative diagonal at every point. -/
private theorem disjoint_iff_forall_lift_notMem_range_diagonal
    (T : Scheme.{u}) (a : T ⟶ S) (σ τ : T ⟶ pullback π a)
    (hσ : σ ≫ pullback.snd π a = 𝟙 T) (hτ : τ ≫ pullback.snd π a = 𝟙 T)
    (hστ : (σ ≫ pullback.fst π a) ≫ π = (τ ≫ pullback.fst π a) ≫ π) :
    Disjoint (Set.range σ) (Set.range τ) ↔
      ∀ t : T, (pullback.lift (σ ≫ pullback.fst π a) (τ ≫ pullback.fst π a) hστ) t ∉
        Set.range (pullback.diagonal π) := by
  classical
  -- Pointwise section equations.
  have hσpt : ∀ t : T, pullback.snd π a (σ t) = t := fun t ↦ by
    have h := congrArg (fun k : T ⟶ T ↦ k t) hσ
    simpa using h
  have hτpt : ∀ t : T, pullback.snd π a (τ t) = t := fun t ↦ by
    have h := congrArg (fun k : T ⟶ T ↦ k t) hτ
    simpa using h
  -- The pair map over `T`, and its comparison map to the self-pullback of `π`.
  have hpair : σ ≫ pullback.snd π a = τ ≫ pullback.snd π a := by rw [hσ, hτ]
  have hgraph : τ ≫ Stacks.AlgebraicGeometry.sectionGraph (pullback.snd π a) σ hσ =
      pullback.lift σ τ hpair := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, Stacks.AlgebraicGeometry.sectionGraph_fst, pullback.lift_fst]
      rw [← Category.assoc, hτ, Category.id_comp]
    · simp [Stacks.AlgebraicGeometry.sectionGraph_snd]
  have hcomp : pullback.lift σ τ hpair ≫
        Stacks.AlgebraicGeometry.fibrePowerPullbackBaseChangeMap
          (IsPullback.of_hasPullback π a).flip =
      pullback.lift (σ ≫ pullback.fst π a) (τ ≫ pullback.fst π a) hστ := by
    refine pullback.hom_ext ?_ ?_ <;>
      simp [Stacks.AlgebraicGeometry.fibrePowerPullbackBaseChangeMap]
  have hdiag : Set.range (pullback.diagonal (pullback.snd π a)) =
      (Stacks.AlgebraicGeometry.fibrePowerPullbackBaseChangeMap
        (IsPullback.of_hasPullback π a).flip) ⁻¹' Set.range (pullback.diagonal π) :=
    Stacks.AlgebraicGeometry.range_diagonal_baseChange (IsPullback.of_hasPullback π a).flip
  have hrange : Set.range σ =
      (Stacks.AlgebraicGeometry.sectionGraph (pullback.snd π a) σ hσ) ⁻¹'
        Set.range (pullback.diagonal (pullback.snd π a)) :=
    Stacks.AlgebraicGeometry.range_section_eq_preimage_range_diagonal _ _ _
  -- At each point, landing on the diagonal is the equality of the two section values.
  have key : ∀ t : T,
      (pullback.lift (σ ≫ pullback.fst π a) (τ ≫ pullback.fst π a) hστ) t ∈
        Set.range (pullback.diagonal π) ↔ σ t = τ t := by
    intro t
    have hT : (pullback.lift σ τ hpair) t ∈
        Set.range (pullback.diagonal (pullback.snd π a)) ↔ σ t = τ t := by
      have hmem : (pullback.lift σ τ hpair) t ∈
          Set.range (pullback.diagonal (pullback.snd π a)) ↔
          Stacks.AlgebraicGeometry.sectionGraph (pullback.snd π a) σ hσ (τ t) ∈
            Set.range (pullback.diagonal (pullback.snd π a)) := by
        rw [← Scheme.Hom.comp_apply, hgraph]
      have hmem2 : Stacks.AlgebraicGeometry.sectionGraph (pullback.snd π a) σ hσ (τ t) ∈
            Set.range (pullback.diagonal (pullback.snd π a)) ↔ τ t ∈ Set.range σ := by
        rw [hrange]
        exact Iff.rfl
      rw [hmem, hmem2]
      constructor
      · rintro ⟨t', ht'⟩
        have ht_eq : t' = t := by
          have h := congrArg (pullback.snd π a) ht'
          rwa [hσpt t', hτpt t] at h
        subst ht_eq
        exact ht'
      · intro h
        exact ⟨t, h⟩
    have hpt : (pullback.lift (σ ≫ pullback.fst π a) (τ ≫ pullback.fst π a) hστ) t =
        Stacks.AlgebraicGeometry.fibrePowerPullbackBaseChangeMap
          (IsPullback.of_hasPullback π a).flip ((pullback.lift σ τ hpair) t) := by
      rw [← Scheme.Hom.comp_apply, ← hcomp]
    have hmem3 : Stacks.AlgebraicGeometry.fibrePowerPullbackBaseChangeMap
          (IsPullback.of_hasPullback π a).flip ((pullback.lift σ τ hpair) t) ∈
          Set.range (pullback.diagonal π) ↔
        (pullback.lift σ τ hpair) t ∈
          Set.range (pullback.diagonal (pullback.snd π a)) := by
      rw [hdiag]
      exact Iff.rfl
    rw [hpt, hmem3]
    exact hT
  constructor
  · intro hdis t ht
    exact Set.disjoint_left.mp hdis ⟨t, rfl⟩ ⟨t, ((key t).mp ht).symm⟩
  · intro hall
    rw [Set.disjoint_left]
    rintro y ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    have ht_eq : t₁ = t₂ := by
      have h := congrArg (pullback.snd π a) ht₂
      rw [hτpt t₂, hσpt t₁] at h
      exact h.symm
    subst ht_eq
    exact hall t₁ ((key t₁).mpr ht₂.symm)

/-- The marked open represents ordered sections in the smooth locus with disjoint images.
The representing map retrieves the sections by pulling back the tautological ones. -/
@[blueprint "smooth_disjoint_section_tuple_locus"]
theorem markedOpen_represents [LocallyOfFinitePresentation π] [IsSeparated π] [Flat π]
    (T : Scheme.{u}) (a : T ⟶ S) (σ : Fin n → (T ⟶ pullback π a))
    (hσ : ∀ i, σ i ≫ pullback.snd π a = 𝟙 T) :
    (∃! b : T ⟶ (markedOpen π n : Scheme),
      b ≫ (markedOpen π n).ι ≫ WidePullback.base (fun _ : Fin n ↦ π) = a ∧
        ∀ i, b ≫ (markedOpen π n).ι ≫ WidePullback.π (fun _ : Fin n ↦ π) i =
          σ i ≫ pullback.fst π a) ↔
      Pairwise (fun i j ↦ Disjoint (Set.range (σ i)) (Set.range (σ j))) ∧
        ∀ i, Set.range (σ i) ⊆ (pullback.snd π a).smoothLocus := by
  classical
  have hcompat : ∀ i, (σ i ≫ pullback.fst π a) ≫ π = a := by
    intro i
    rw [Category.assoc, pullback.condition, ← Category.assoc, hσ i, Category.id_comp]
  let L : T ⟶ sectionTupleScheme π (Fin n) :=
    WidePullback.lift a (fun i ↦ σ i ≫ pullback.fst π a) hcompat
  have hLπ : ∀ i, L ≫ WidePullback.π (fun _ : Fin n ↦ π) i =
      σ i ≫ pullback.fst π a := fun i ↦ WidePullback.lift_π _ _ _ _ i
  have hLbase : L ≫ WidePullback.base (fun _ : Fin n ↦ π) = a :=
    WidePullback.lift_base _ _ _ _
  have hsmooth : (pullback.snd π a).smoothLocus =
      (pullback.fst π a) ⁻¹ᵁ π.smoothLocus :=
    Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback π a) (Or.inl inferInstance)
  have hmem : ∀ w : sectionTupleScheme π (Fin n), w ∈ markedOpen π n ↔
      (∀ i, WidePullback.π (fun _ : Fin n ↦ π) i w ∈ (π.smoothLocus : Set Z)) ∧
        ∀ ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2},
          (pullback.lift (WidePullback.π (fun _ : Fin n ↦ π) ij.val.1)
            (WidePullback.π (fun _ : Fin n ↦ π) ij.val.2) (by simp)) w ∉
            Set.range (pullback.diagonal π) := by
    intro w
    simp only [markedOpen, TopologicalSpace.Opens.mem_mk, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
  have hι_range : Set.range (markedOpen π n).ι =
      ((markedOpen π n : (sectionTupleScheme π (Fin n)).Opens) : Set _) :=
    AlgebraicGeometry.Scheme.Opens.range_ι _
  -- Pointwise values of `L` under the projections and the pair maps.
  have hprept : ∀ (i : Fin n) (t : T),
      WidePullback.π (fun _ : Fin n ↦ π) i (L t) = pullback.fst π a (σ i t) := by
    intro i t
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hLπ i]
  have hpairpt : ∀ (i j : Fin n) (t : T),
      (pullback.lift (WidePullback.π (fun _ : Fin n ↦ π) i)
        (WidePullback.π (fun _ : Fin n ↦ π) j)
        (by rw [WidePullback.π_arrow, WidePullback.π_arrow])) (L t) =
        (pullback.lift (σ i ≫ pullback.fst π a) (σ j ≫ pullback.fst π a)
          (by rw [hcompat i, hcompat j])) t := by
    intro i j t
    have hmorph : L ≫ pullback.lift (WidePullback.π (fun _ : Fin n ↦ π) i)
          (WidePullback.π (fun _ : Fin n ↦ π) j)
          (by rw [WidePullback.π_arrow, WidePullback.π_arrow]) =
        pullback.lift (σ i ≫ pullback.fst π a) (σ j ≫ pullback.fst π a)
          (by rw [hcompat i, hcompat j]) := by
      refine pullback.hom_ext ?_ ?_ <;> simp [Category.assoc, hLπ]
    rw [← Scheme.Hom.comp_apply, hmorph]
  -- The range of `L` lies in the marked open iff the sections are disjoint and smooth.
  have hrange_iff : Set.range L ⊆
        ((markedOpen π n : (sectionTupleScheme π (Fin n)).Opens) : Set _) ↔
      Pairwise (fun i j ↦ Disjoint (Set.range (σ i)) (Set.range (σ j))) ∧
        ∀ i, Set.range (σ i) ⊆ (pullback.snd π a).smoothLocus := by
    constructor
    · intro hsub
      constructor
      · intro i j hij
        refine (disjoint_iff_forall_lift_notMem_range_diagonal π T a (σ i) (σ j)
          (hσ i) (hσ j) (by rw [hcompat i, hcompat j])).mpr ?_
        intro t
        rw [← hpairpt i j t]
        have hLt : L t ∈ markedOpen π n := hsub ⟨t, rfl⟩
        exact (hmem (L t)).mp hLt |>.2 ⟨(i, j), hij⟩
      · intro i y hy
        obtain ⟨t, rfl⟩ := hy
        have hLt : L t ∈ markedOpen π n := hsub ⟨t, rfl⟩
        have hsm := ((hmem (L t)).mp hLt).1 i
        rw [hprept i t] at hsm
        rw [hsmooth]
        exact hsm
    · rintro ⟨hdisj, hsm⟩ y hy
      obtain ⟨t, rfl⟩ := hy
      show L t ∈ markedOpen π n
      rw [hmem]
      constructor
      · intro i
        rw [hprept i t]
        have hi := hsm i ⟨t, rfl⟩
        rw [hsmooth] at hi
        exact hi
      · intro ij
        rw [hpairpt ij.val.1 ij.val.2 t]
        exact (disjoint_iff_forall_lift_notMem_range_diagonal π T a
          (σ ij.val.1) (σ ij.val.2) (hσ ij.val.1) (hσ ij.val.2)
          (by rw [hcompat ij.val.1, hcompat ij.val.2])).mp
          (hdisj ij.property) t
  -- Existence and uniqueness of the factorisation through the open.
  have hexists : (∃! b : T ⟶ (markedOpen π n : Scheme),
        b ≫ (markedOpen π n).ι ≫ WidePullback.base (fun _ : Fin n ↦ π) = a ∧
          ∀ i, b ≫ (markedOpen π n).ι ≫ WidePullback.π (fun _ : Fin n ↦ π) i =
            σ i ≫ pullback.fst π a) ↔
      Set.range L ⊆ ((markedOpen π n : (sectionTupleScheme π (Fin n)).Opens) : Set _) := by
    constructor
    · rintro ⟨b, hb, -⟩
      have hLb : b ≫ (markedOpen π n).ι = L := by
        refine WidePullback.hom_ext _ _ _ ?_ ?_
        · intro i
          rw [Category.assoc, hb.2 i]
          exact (hLπ i).symm
        · rw [Category.assoc, hb.1]
          exact hLbase.symm
      rintro y ⟨t, rfl⟩
      rw [← hLb, Scheme.Hom.comp_apply, ← hι_range]
      exact ⟨b t, rfl⟩
    · intro hsub
      have hsub' : Set.range L ⊆ Set.range (markedOpen π n).ι := by
        rw [hι_range]
        exact hsub
      refine ⟨AlgebraicGeometry.IsOpenImmersion.lift (markedOpen π n).ι L hsub',
        ⟨?_, ?_⟩, ?_⟩
      · rw [← Category.assoc, AlgebraicGeometry.IsOpenImmersion.lift_fac]
        exact hLbase
      · intro i
        rw [← Category.assoc, AlgebraicGeometry.IsOpenImmersion.lift_fac]
        exact hLπ i
      · intro b' hb'
        have hLb' : b' ≫ (markedOpen π n).ι = L := by
          refine WidePullback.hom_ext _ _ _ ?_ ?_
          · intro i
            rw [Category.assoc, hb'.2 i]
            exact (hLπ i).symm
          · rw [Category.assoc, hb'.1]
            exact hLbase.symm
        exact (cancel_mono (markedOpen π n).ι).mp
          (hLb'.trans (AlgebraicGeometry.IsOpenImmersion.lift_fac
            (markedOpen π n).ι L hsub').symm)
  exact hexists.trans hrange_iff


/-- An open in the fiber power representing ordered, disjoint smooth sections. -/
structure MarkedIncidence [LocallyOfFinitePresentation π] where
  locus : (sectionTupleScheme π (Fin n)).Opens
  represents (T : Scheme.{u}) (a : T ⟶ S) (σ : Fin n → (T ⟶ pullback π a))
      (hσ : ∀ i, σ i ≫ pullback.snd π a = 𝟙 T) :
    (∃! b : T ⟶ (locus : Scheme),
      b ≫ locus.ι ≫ WidePullback.base (fun _ : Fin n ↦ π) = a ∧
        ∀ i, b ≫ locus.ι ≫ WidePullback.π (fun _ : Fin n ↦ π) i =
          σ i ≫ pullback.fst π a) ↔
      Pairwise (fun i j ↦ Disjoint (Set.range (σ i)) (Set.range (σ j))) ∧
        ∀ i, Set.range (σ i) ⊆ (pullback.snd π a).smoothLocus

namespace MarkedIncidence

variable {π n} [LocallyOfFinitePresentation π] (D : MarkedIncidence π n)

/-- The morphism to the base forgetting the markings. -/
def forget : (D.locus : Scheme) ⟶ S :=
  D.locus.ι ≫ WidePullback.base (fun _ : Fin n ↦ π)

/-- The tautological ordered sections of the universal curve over the marked locus.
The codomain is the ordinary fiber product of `π` with `D.forget`. The map to `Z`
is the open immersion of the marked locus into the n-fold fiber power
`sectionTupleScheme π (Fin n)`, followed by the `i`-th projection. -/
@[no_expose] def sectionAt (i : Fin n) : (D.locus : Scheme) ⟶ pullback π D.forget :=
  pullbackSection π D.forget
    ((D.locus.ι : (D.locus : Scheme) ⟶ sectionTupleScheme π (Fin n)) ≫
      WidePullback.π (fun _ : Fin n ↦ π) i)
    (by simp [forget])


@[reassoc (attr := simp)]
theorem sectionAt_snd (i : Fin n) :
    D.sectionAt i ≫ pullback.snd π D.forget = 𝟙 (D.locus : Scheme) :=
  pullbackSection_snd _ _ _ _


end MarkedIncidence

end HodgeAtoms.HilbertGraph
