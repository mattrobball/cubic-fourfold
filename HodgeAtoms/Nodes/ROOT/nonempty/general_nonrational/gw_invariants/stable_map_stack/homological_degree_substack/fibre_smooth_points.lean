module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child2
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import TauCeti.Topology.KrullDimension.Irreducible
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)

/-- Each irreducible component of a complex fibre of a prestable family carries a complex point
in an open set of the total space on which the family is smooth and which meets no other
component of that fibre. -/
theorem exists_smooth_point_on_fiber_component {C S : Scheme.{0}} (π : C ⟶ S)
    [PrestableFamily π] (b : B ⟶ S) [IsClosedImmersion b]
    (Z : Set ↥(pullback π b)) (hZ : Z ∈ irreducibleComponents ↥(pullback π b)) :
    ∃ (V : C.Opens) (x : B ⟶ C), Smooth (V.ι ≫ π) ∧ x ≫ π = b ∧
      x (IsLocalRing.closedPoint ℂ) ∈ V ∧
      ∀ Z' ∈ irreducibleComponents ↥(pullback π b), Z' ≠ Z →
        ∀ z ∈ Z', pullback.fst π b z ∉ V := by
  classical
  let D : Scheme := pullback π b
  have : PrestableFamily (pullback.snd π b) := inferInstanceAs (PrestableFamily (pullback.snd π b))
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π b)
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace (pullback.snd π b)
  have : AlgebraicGeometry.IsNoetherian D := {}
  have : JacobsonSpace D := LocallyOfFiniteType.jacobsonSpace (pullback.snd π b)
  have hfin : (irreducibleComponents D).Finite := finite_irreducibleComponents_of_isNoetherian
  have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  let η : D := hZ.1.genericPoint
  have hgen := hZ.1.isGenericPoint_genericPoint hZc
  have hηZ : η ∈ Z := hgen.mem
  have hsm : η ∈ (pullback.snd π b).smoothLocus := by
    by_contra h
    letI : D.Over (Spec (.of ℂ)) := ⟨pullback.snd π b⟩
    have : IsProper (D ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (pullback.snd π b))
    have hF : (((pullback.snd π b).smoothLocus : Set D)ᶜ).Finite :=
      D.finite_compl_smoothLocus (K := ℂ)
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := pullback.snd π b))
    have hFc : IsClosed (((pullback.snd π b).smoothLocus : Set D)ᶜ) :=
      (pullback.snd π b).smoothLocus.isOpen.isClosed_compl
    have hZF : Z ⊆ (((pullback.snd π b).smoothLocus : Set D)ᶜ) := by
      rw [← hgen.def]
      exact closure_minimal (Set.singleton_subset_iff.2 h) hFc
    have h1 : topologicalKrullDim Z = (1 : ℕ) := TauCeti.isPureDimensional_iff.1
      (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_pureDimension
        π ℂ b) Z hZ
    have hc : IsClosed (Z ∩ closedPoints D) := by
      rw [← Set.biUnion_of_singleton (Z ∩ closedPoints D)]
      exact ((hF.subset hZF).inter_of_left _).isClosed_biUnion
        fun x hx => mem_closedPoints_iff.1 hx.2
    have hcl : closure (Z ∩ closedPoints D) = Z := JacobsonSpace.closure_inter_closedPoints hZc
    rw [hc.closure_eq] at hcl
    have hηc : η ∈ closedPoints D := (show η ∈ Z ∩ closedPoints D by rw [hcl]; exact hηZ).2
    have hZ1 : Z = {η} := by
      rw [← hgen.def, (mem_closedPoints_iff.1 hηc).closure_eq]
    have hsub : Subsingleton Z := by
      rw [hZ1]
      infer_instance
    have : IrreducibleSpace Z := isIrreducible_iff_irreducibleSpace.1 hZ.1
    rw [TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.2 hsub] at h1
    exact zero_ne_one h1
  have hηO : ∀ Z' ∈ irreducibleComponents D, Z' ≠ Z → η ∉ Z' := by
    intro Z' hZ' hne h
    have hsub : Z ⊆ Z' := by
      rw [← hgen.def]
      exact closure_minimal (Set.singleton_subset_iff.2 h)
        (isClosed_of_mem_irreducibleComponents Z' hZ')
    exact hne (Set.Subset.antisymm (hZ.2 hZ'.1 hsub) hsub)
  set F : Set C := ⋃ Z' ∈ {Z' | Z' ∈ irreducibleComponents D ∧ Z' ≠ Z}, pullback.fst π b '' Z'
    with hF
  have hFc : IsClosed F := by
    refine Set.Finite.isClosed_biUnion (hfin.subset fun _ h => h.1) fun Z' hZ' => ?_
    exact (pullback.fst π b).isClosedEmbedding.isClosedMap _
      (isClosed_of_mem_irreducibleComponents Z' hZ'.1)
  set V : C.Opens := π.smoothLocus ⊓ ⟨Fᶜ, hFc.isOpen_compl⟩ with hV
  have hpre : (pullback.snd π b).smoothLocus = pullback.fst π b ⁻¹ᵁ π.smoothLocus :=
    Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback π b) (Or.inl inferInstance)
  have hinj : Function.Injective (pullback.fst π b) :=
    (pullback.fst π b).isClosedEmbedding.injective
  have hηV : pullback.fst π b η ∈ V := by
    refine ⟨?_, ?_⟩
    · change η ∈ pullback.fst π b ⁻¹ᵁ π.smoothLocus
      rw [← hpre]
      exact hsm
    · change pullback.fst π b η ∉ F
      intro h
      simp only [hF, Set.mem_iUnion] at h
      obtain ⟨Z', hZ', z, hz, h⟩ := h
      exact hηO Z' hZ'.1 hZ'.2 (hinj h ▸ hz)
  have hne : (pullback.fst π b ⁻¹' (V : Set C) ∩ closedPoints D).Nonempty :=
    nonempty_inter_closedPoints ⟨η, hηV⟩
      (V.isOpen.preimage (pullback.fst π b).continuous).isLocallyClosed
  obtain ⟨d, hdV, hdc⟩ := hne
  obtain ⟨y, hy, hy2⟩ : ∃ y : B ⟶ D, y ≫ pullback.snd π b = 𝟙 _ ∧
      y (IsLocalRing.closedPoint ℂ) = d :=
    ⟨pointOfClosedPoint (pullback.snd π b) d hdc, pointOfClosedPoint_comp _ _ _,
      pointOfClosedPoint_apply _ _ _ _⟩
  refine ⟨V, y ≫ pullback.fst π b, ?_, ?_, ?_, ?_⟩
  · exact (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus π V).2 inf_le_left
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hy, Category.id_comp]
  · change pullback.fst π b (y (IsLocalRing.closedPoint ℂ)) ∈ V
    rw [hy2]
    exact hdV
  · intro Z' hZ' hne z hz h
    exact h.2 (Set.mem_biUnion (show Z' ∈ {Z' | Z' ∈ irreducibleComponents D ∧ Z' ≠ Z} from
      ⟨hZ', hne⟩) ⟨z, hz, rfl⟩)

end HodgeAtoms
