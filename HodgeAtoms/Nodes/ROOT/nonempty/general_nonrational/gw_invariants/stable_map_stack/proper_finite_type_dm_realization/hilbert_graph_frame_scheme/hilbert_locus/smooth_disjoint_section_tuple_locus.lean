module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.SectionTupleScheme
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.smooth_disjoint_section_tuple_locus_public.markedOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.smooth_disjoint_section_tuple_locus_public.markedOpen.api

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (sectionTupleScheme)

namespace HodgeAtoms.HilbertGraph

variable {Z S : Scheme.{u}} (π : Z ⟶ S) (n : ℕ)





namespace MarkedIncidence

variable {π n} [LocallyOfFinitePresentation π] (D : MarkedIncidence π n)





/-- The tautological sections have disjoint images in the relative smooth locus. -/
theorem sectionAt_valid :
    Pairwise (fun i j ↦ Disjoint (Set.range (D.sectionAt i)) (Set.range (D.sectionAt j))) ∧
      ∀ i, Set.range (D.sectionAt i) ⊆ (pullback.snd π D.forget).smoothLocus := by
  apply (D.represents _ D.forget D.sectionAt D.sectionAt_snd).mp
  refine ⟨𝟙 _, ⟨by simp [forget], fun i ↦ ?_⟩, fun b hb ↦ ?_⟩
  · simpa only [Category.id_comp] using (D.sectionAt_fst i).symm
  · have h : b ≫ D.locus.ι = 𝟙 _ ≫ D.locus.ι := by
      apply WidePullback.hom_ext
      · intro i
        simpa using hb.2 i
      · simpa [forget] using hb.1
    exact (cancel_mono D.locus.ι).mp h

end MarkedIncidence

end HodgeAtoms.HilbertGraph
