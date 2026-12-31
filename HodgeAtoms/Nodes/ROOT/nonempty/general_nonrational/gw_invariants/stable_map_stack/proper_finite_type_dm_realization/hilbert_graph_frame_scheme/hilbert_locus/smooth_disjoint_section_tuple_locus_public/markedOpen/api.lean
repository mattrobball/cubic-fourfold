module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.SectionTupleScheme
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.smooth_disjoint_section_tuple_locus_public.markedOpen
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.smooth_disjoint_section_tuple_locus_public.markedOpen

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (sectionTupleScheme)

namespace HodgeAtoms.HilbertGraph

variable {Z S : Scheme.{u}} (π : Z ⟶ S) (n : ℕ)





namespace MarkedIncidence

variable {π n} [LocallyOfFinitePresentation π] (D : MarkedIncidence π n)



@[reassoc (attr := simp)]
theorem sectionAt_fst (i : Fin n) :
    D.sectionAt i ≫ pullback.fst _ _ =
      D.locus.ι ≫ WidePullback.π (fun _ : Fin n ↦ π) i :=
  pullbackSection_fst _ _ _ _



end MarkedIncidence

end HodgeAtoms.HilbertGraph
