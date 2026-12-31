module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberTrivialOpenForward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberTrivialOpenProof

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

universe u

/-- The locus where an invertible sheaf on a genus-zero prestable family is trivial
on geometric fibres is open in the base. -/
@[blueprint "fiber_trivial_locus_open"]
theorem exists_opens_fiber_trivial_iff {S X : Scheme.{u}} (π : X ⟶ S)
    [PrestableFamily π] (hgenus : Stack.GenusZero π) [IsLocallyNoetherian S]
    (L : InvertibleSheaf X) :
    ∃ U : S.Opens, ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
      (∀ x : Spec (.of K), t x ∈ U) ↔
        Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj L ≅
          InvertibleSheaf.trivial (pullback π t)) := by
  obtain ⟨U, hUmax, hUfwd⟩ := exists_opens_fiber_trivial_forward π L
  refine ⟨U, fun K _ _ t => ⟨fun hx => hUfwd K t hx, fun htriv x => ?_⟩⟩
  obtain ⟨V, hzV, hVtriv⟩ :=
    exists_open_trivial_of_geometric_fiber_trivial π hgenus L (t x)
      ⟨K, inferInstance, inferInstance, t,
        congrArg t (Subsingleton.elim default x), htriv⟩
  exact hUmax V hVtriv hzV

end HodgeAtoms.HilbertGraph
