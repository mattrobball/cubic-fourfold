module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.lift_geometric_point_of_nonempty_fiber
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Smooth atlases lift geometric points, even when smoothness and surjectivity
are witnessed by different presentations. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts"]
theorem SmoothAtlas.lift_geometricPoint {F : SchPseudofunctor.{u}} (A : SmoothAtlas F)
    (K : Type u) [Field K] [IsAlgClosed K] (x : F.obj ⟨op (Spec (.of K))⟩) :
    ∃ a : Spec (.of K) ⟶ A.U,
      Nonempty ((A.map.app ⟨op (Spec (.of K))⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ A.U)) from ⟨⟨a⟩⟩) ≅ x) := by
  let S := Spec (.of K)
  let e := Pseudofunctor.yonedaEquiv.{u + 1} F S
  let t : (schemeStack S).toSchPseudofunctor.StrongTrans F := e.inverse.obj x
  obtain ⟨R, hR⟩ := ((isRepresentableWith_iff _).mp A.isSurjective).2.2 S t
  obtain ⟨p, hp⟩ := (holdsViaSome_iff_exists _).mp hR
  obtain ⟨z, -⟩ := hp.surj (IsLocalRing.closedPoint K)
  obtain ⟨Q, hQ⟩ := ((isRepresentableWith_iff _).mp A.isSmooth).2.2 S t
  obtain ⟨q, hq⟩ := (holdsViaSome_iff_exists _).mp hQ
  have hft : LocallyOfFiniteType (yoneda.preimage (q.a ≫ Q.toBase)) := by infer_instance
  obtain ⟨a, ⟨h⟩⟩ := lift_geometricPoint_of_nonempty_fiber A.map (K := K) t R
    (Points.map p.a (schemePoint p.U z)) Q q hft
  exact ⟨a.down.as, ⟨h ≪≫ e.counitIso.app x⟩⟩

end HodgeAtoms.Stack
