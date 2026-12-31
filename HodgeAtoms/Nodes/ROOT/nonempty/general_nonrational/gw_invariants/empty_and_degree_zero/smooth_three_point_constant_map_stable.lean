module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms

universe u

/-- A prestable map whose pointed source curve family is smooth over the base and has at
least three markings is stable. -/
@[blueprint "smooth_three_point_constant_map_stable"]
theorem smoothPointed_isStableMap {T V : Scheme.{u}} {q : V ⟶ T} {n : ℕ}
    (F : PrestableMap q n) [Smooth F.curve.toBase] (hn : 3 ≤ n) : PrestableMap.IsStableMap F := by
  apply (PrestableMap.isStableMap_iff F).mpr
  intro Ω _ _ x
  apply (PrestableMap.isStableFiber_iff _).mpr
  let P := (F.pullback x).curve
  have : Smooth P.toBase := by
    rw [show P = F.curve.pullback x from F.pullback_curve x, F.curve.pullback_toBase x]
    exact (inferInstance : Smooth (pullback.snd F.curve.toBase x))
  have : Smooth (P.total ↘ Spec (.of Ω)) := by
    rw [P.over_eq_toBase]
    infer_instance
  have : ConnectedSpace P.total :=
    GeometricallyConnected.connectedSpace_of_subsingleton P.toBase
  have : IrreducibleSpace P.total :=
    TauCeti.AlgebraicGeometry.Smooth.irreducibleSpace_of_connectedSpace P.toBase
  have : Subsingleton P.dualGraph.Vertex :=
    P.total.subsingleton_dualGraph_vertex_of_smoothLocus_eq_top P.markingPoint
      (Scheme.Hom.smoothLocus_eq_top _)
  -- Every marking is on the unique component, so even genus zero suffices.
  suffices h : ∀ v, 0 < P.dualGraph.logCanonicalDegree v from fun v _ ↦ h v
  intro v
  have hm : P.dualGraph.numMarkings v = n := by
    rw [TauCeti.DualGraph.numMarkings_def]
    simp [Subsingleton.elim _ v]
  rw [TauCeti.DualGraph.logCanonicalDegree_def, hm]
  omega

end HodgeAtoms
