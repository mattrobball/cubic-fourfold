module
import TauCeti.Topology.ConnectedComponents
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_infinite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.core_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_ranges
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A geometric star whose arm ends are isolated above the fixed locus
agrees with the reference decomposition, including its attaching points. -/
theorem bigJFixed_complex_star {K : Type} [Field K] {Q : Scheme.{0}} {m : ℕ}
    {I J : Type} [Finite I] [Finite J] {n : I → ℕ}
    (X : PointedPrestableFamily (Spec (.of K)) m)
    (Y : ∀ i, PointedPrestableFamily (Spec (.of K)) (n i))
    (a : X.total ⟶ Q) [IsClosedImmersion a]
    (b : ∀ i, (Y i).total ⟶ Q) [∀ i, IsClosedImmersion (b i)]
    (Z : Set Q) (x : Q) (hx : x ∈ Set.range a) (az : Set.range a ⊆ Z)
    (cover : Set.range a ∪ (⋃ i, Set.range (b i)) = Set.univ)
    (dis : ∀ i j, i ≠ j → Disjoint (Set.range (b i)) (Set.range (b j)))
    (t : ∀ i, (Y i).total)
    (meet : ∀ i, Set.range (b i) ∩ Set.range a = {b i (t i)})
    (thin : ∀ i, connectedComponentIn ((b i) ⁻¹' Z) (t i) = {t i}) :
    let A := connectedComponentIn Z x
    Set.range a = A ∧
    ∀ (C : J → Set Q) (w : J → Q),
      (∀ j, IsClosed (C j)) → (∀ j k, j ≠ k → Disjoint (C j) (C k)) →
      A ∪ (⋃ j, C j) = Set.univ → (∀ j, C j ∩ A = {w j}) →
      (∀ j, _root_.IsPreconnected (C j)) → (∀ j, (C j).Infinite) →
      ∃ σ : I ≃ J, ∀ i, Set.range (b i) = C (σ i) ∧ b i (t i) = w (σ i) := by
  intro A
  have : ConnectedSpace X.total := GeometricallyConnected.connectedSpace_of_subsingleton X.toBase
  have core : A = Set.range a := by
    refine bigJFixed_core_retract (Set.range a) Z (fun i => Set.range (b i))
      (fun i => b i (t i)) x a.isClosedEmbedding.isClosed_range
      (fun i => (b i).isClosedEmbedding.isClosed_range) (isPreconnected_range a.continuous)
      hx az ?_ dis meet ?_
    · intro y
      have hy : y ∈ Set.range a ∪ (⋃ i, Set.range (b i)) := cover.symm ▸ Set.mem_univ y
      exact hy.imp_right Set.mem_iUnion.mp
    · intro i
      rw [← (b i).isClosedEmbedding.isInducing.image_connectedComponentIn_preimage
        (show connectedComponentIn (Z ∩ Set.range (b i)) (b i (t i)) ⊆ Set.range (b i)
          from (connectedComponentIn_subset _ _).trans Set.inter_subset_right),
        Set.preimage_inter,Set.preimage_range,Set.inter_univ,thin,Set.image_singleton,← meet]
      exact Set.inter_subset_right
  refine ⟨core.symm,?_⟩
  rw [core]
  intro C w cc dc cov inter pc inf
  have good (i : I) : _root_.IsPreconnected (Set.range (b i)) ∧
      (Set.range (b i) ∩ Set.range a).Subsingleton ∧ (Set.range (b i)).Infinite := by
    have : ConnectedSpace (Y i).total :=
      GeometricallyConnected.connectedSpace_of_subsingleton (Y i).toBase
    have : PrestableFamily (Y i).toBase := (Y i).prestableFamily
    refine ⟨isPreconnected_range (b i).continuous,by rw [meet]; exact Set.subsingleton_singleton,
      ?_⟩
    have h := bigJFixed_punctured_infinite (Y i).toBase (𝟙 _)
      (by rw [show Set.range (𝟙 (Y i).total) = Set.univ from
        Set.eq_univ_of_forall (fun y => ⟨y,rfl⟩),Set.compl_univ]; exact Set.finite_empty) (t i)
    exact (h.image (b i).isClosedEmbedding.injective.injOn).mono (Set.image_subset_range _ _)
  obtain ⟨σ,hσ,_⟩ := bigJFixed_match_ranges (Set.range a) a.isClosedEmbedding.isClosed_range
    (fun i : Empty => i.elim) (fun i => Set.range (b i)) Empty.elim C Empty.elim
    (fun i => (b i).isClosedEmbedding.isClosed_range) dis cover (fun l => l.elim)
    (fun i => ⟨(good i).1,(good i).2.1,Or.inr (good i).2.2⟩) cc dc cov (fun l => l.elim)
    (fun j => ⟨pc j,by rw [inter]; exact Set.subsingleton_singleton,Or.inr (inf j)⟩)
  · refine ⟨σ,fun i => ⟨hσ i,?_⟩⟩
    exact Set.singleton_injective ((meet i).symm.trans (by rw [hσ,inter]))
end HodgeAtoms
