module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_local_lift
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Atlas lift of an object: every object `x` of `𝒳` over `T` lifts, after an étale
surjective base change `e : cov ⟶ T`, through the smooth atlas `A`, with a lift
isomorphism `ε`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.obj_data`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift"]
theorem atlasLift_exists {S : Scheme.{u}} {𝒳 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) {T : Scheme.{u}}
    (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))) :
    ∃ (cov : Scheme.{u}) (e : cov ⟶ T) (s : cov ⟶ A.U)
      (_ε : (A.map.app (.mk (op cov))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov ⟶ A.U)) from ⟨⟨s⟩⟩) ≅
        (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x),
      Etale e ∧ Surjective e := by
  classical
  -- the scheme point classified by `x`, via the 2-Yoneda equivalence
  let t : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor :=
    (Pseudofunctor.yonedaEquiv 𝒳.X.toSchPseudofunctor T).inverse.obj x
  -- a big fppf site containing `T`
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_contains T
  obtain ⟨cov, e, s, -, heEt, heSurj, ⟨φ⟩⟩ :=
    exists_etale_local_lift_atlas B A hB t
  -- the value of `t` at the point `e` is the pullback of `x` along `e`
  have ht : (t.app (.mk (op cov))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (cov ⟶ T)) from ⟨⟨e⟩⟩) =
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x :=
    rfl
  exact ⟨cov, e, s, φ.symm.trans (eqToIso ht), heEt, heSurj⟩

end HodgeAtoms.Stack.StacksBridge
