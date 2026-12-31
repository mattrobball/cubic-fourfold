module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import Mathlib.Data.FunLike.Fintype
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The fibre degree over the identity base point is the Euler degree on the source. -/
@[blueprint "fiber_euler_degree_identity"]
theorem fiberEulerDegree_identity
    {k : Type*} [Field k] (C : Over (Spec (.of k))) {Y : Scheme} (f : C.left ⟶ Y)
    (L : InvertibleSheaf Y) :
    fiberEulerDegree C.hom f L k (𝟙 (Spec (.of k))) =
      ((InvertibleSheaf.pullback f).obj L).eulerDegree k := by
  let fiber := pullback C.hom (𝟙 (Spec (.of k)))
  let p := pullback.fst C.hom (𝟙 (Spec (.of k)))
  letI : fiber.Over (Spec (.of k)) := ⟨pullback.snd C.hom (𝟙 (Spec (.of k)))⟩
  have hp : IsIso p := by
    dsimp [p]
    infer_instance
  letI := hp
  have hbase : p ≫ C.hom = fiber ↘ Spec (.of k) := by
    change pullback.fst C.hom (𝟙 (Spec (.of k))) ≫ C.hom =
      pullback.snd C.hom (𝟙 (Spec (.of k)))
    simpa using (pullback.condition (f := C.hom) (g := 𝟙 (Spec (.of k))))
  have hdeg := LineBundleClass.eulerDegree_pullback_of_isIso (k := k) p hbase
    (LineBundleClass.pullback f (LineBundleClass.mk L))
  simpa only [fiberEulerDegree, fiber, p, ← LineBundleClass.eulerDegree_mk,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_comp] using hdeg

end HodgeAtoms.HilbertGraph
