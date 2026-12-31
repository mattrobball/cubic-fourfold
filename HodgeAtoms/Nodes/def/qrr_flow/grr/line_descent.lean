module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pol_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberTrivialOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame.fibre_trivial_pushforward
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
namespace HodgeAtoms
open Stack

open InvertibleSheaf (tensorProduct dual)

/-- Over a locally finite type complex base the triviality of a line
on fibres of a rational tree can be tested on points rational over the algebraically closed ground field. -/
theorem qrrFlowGRRClosedTest {k : Type} [Field k] [IsAlgClosed k] {S X : Scheme.{0}} (b : S ⟶ Spec (.of k))
    [LocallyOfFiniteType b] (π : X ⟶ S) [PrestableFamily π] (hg : GenusZero π)
    (W : InvertibleSheaf X)
    (h : ∀ t : Spec (.of k) ⟶ S, t ≫ b = 𝟙 _ →
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj W ≅
        InvertibleSheaf.trivial (pullback π t))) :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj W ≅
        InvertibleSheaf.trivial (pullback π t)) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian b
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace b
  obtain ⟨U, hU⟩ := HilbertGraph.exists_opens_fiber_trivial_iff π hg W
  intro K _ _ t
  refine (hU K t).mp fun x => ?_
  by_contra hx
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints
    (Z := (U : Set S)ᶜ) ⟨t x, hx⟩ U.isOpen.isClosed_compl.isLocallyClosed
  have hc' : IsClosed ({y} : Set S) := hc
  have e := (hU k (pointOfClosedPoint b y hc')).mpr
    (h _ (pointOfClosedPoint_comp b y hc')) default
  rw [pointOfClosedPoint_apply] at e
  exact hy e

/-- A line trivial on rational fibres is the pullback of its restriction
to any section. The section specifies the possible base twist. -/
theorem qrrFlowGRRSectionDescent {k : Type} [Field k] [IsAlgClosed k] {S X : Scheme.{0}} (b : S ⟶ Spec (.of k))
    [LocallyOfFiniteType b] (π : X ⟶ S) [PrestableFamily π] (hg : GenusZero π)
    (σ : S ⟶ X) (hs : σ ≫ π = 𝟙 _) (W : InvertibleSheaf X)
    (h : ∀ t : Spec (.of k) ⟶ S, t ≫ b = 𝟙 _ →
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj W ≅
        InvertibleSheaf.trivial (pullback π t))) :
    Nonempty (W ≅ (InvertibleSheaf.pullback π).obj ((InvertibleSheaf.pullback σ).obj W)) := by
  obtain ⟨hi, he⟩ := genusZero_pushforward_isInvertible_of_fiber_trivial π hg W (by
    intro K _ _ t
    obtain ⟨u⟩ := qrrFlowGRRClosedTest b π hg W h K t
    rw [← InvertibleSheaf.pullback_obj_obj]
    exact ⟨(ObjectProperty.ι _).mapIso u⟩)
  let A : InvertibleSheaf S := ⟨(Scheme.Modules.pushforward π).obj W.obj, hi⟩
  let e : (InvertibleSheaf.pullback π).obj A ≅ W :=
    ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.pullback_obj_obj π A) ≪≫
      asIso ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app W.obj))
  let f : (InvertibleSheaf.pullback σ).obj W ≅ A :=
    (InvertibleSheaf.pullback σ).mapIso e.symm ≪≫
      (InvertibleSheaf.pullbackComp σ π).app A ≪≫
      eqToIso (congrArg (fun p => (InvertibleSheaf.pullback p).obj A) hs) ≪≫
      (InvertibleSheaf.pullbackId S).app A
  exact ⟨e.symm ≪≫ (InvertibleSheaf.pullback π).mapIso f.symm⟩

/-- The quotient of two fibrewise equal lines comes from the quotient
of their restrictions along a single marking. -/
theorem qrrFlowGRRLineDescent {k : Type} [Field k] [IsAlgClosed k] {S X : Scheme.{0}} (b : S ⟶ Spec (.of k))
    [LocallyOfFiniteType b] (π : X ⟶ S) [PrestableFamily π] (hg : GenusZero π)
    (σ : S ⟶ X) (hs : σ ≫ π = 𝟙 _) (L M : InvertibleSheaf X)
    (h : ∀ t : Spec (.of k) ⟶ S, t ≫ b = 𝟙 _ →
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj L ≅
        (InvertibleSheaf.pullback (pullback.fst π t)).obj M)) :
    Nonempty (tensorProduct L (dual M) ≅
      (InvertibleSheaf.pullback π).obj (tensorProduct ((InvertibleSheaf.pullback σ).obj L)
        (dual ((InvertibleSheaf.pullback σ).obj M)))) := by
  have comp {T : Scheme.{0}} (f : T ⟶ X) :
      (InvertibleSheaf.pullback f).obj (tensorProduct L (dual M)) ≅
        tensorProduct ((InvertibleSheaf.pullback f).obj L)
          (dual ((InvertibleSheaf.pullback f).obj M)) :=
    InvertibleSheaf.pullbackTensorProductIso f L (dual M) ≪≫
      InvertibleSheaf.tensorProductCongrRight (InvertibleSheaf.pullbackDualIso f M)
  obtain ⟨e⟩ := qrrFlowGRRSectionDescent b π hg σ hs (tensorProduct L (dual M)) (by
    intro t ht
    obtain ⟨u⟩ := h t ht
    exact ⟨comp (pullback.fst π t) ≪≫ InvertibleSheaf.tensorProductCongrLeft u ≪≫
      InvertibleSheaf.tensorDualIso _⟩)
  exact ⟨e ≪≫ (InvertibleSheaf.pullback π).mapIso (comp σ)⟩

end HodgeAtoms
