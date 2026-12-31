module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- `W.liftOverStack φ` is a fiberwise equivalence when `φ` is fiberwise full and faithful and
hits every object of `W` up to isomorphism. -/
theorem ClosedSubstack.liftOverStack_isFiberwiseEquiv {B : Scheme.{u}} {G X : StackOver B}
    (W : ClosedSubstack X.X) (φ : StackOver.Hom G X)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.X.toSchPseudofunctor.obj T),
      W.objects.prop T ((φ.left.app T).toFunctor.obj w))
    (hFull : ∀ T, (φ.left.app T).toFunctor.Full)
    (hFaith : ∀ T, (φ.left.app T).toFunctor.Faithful)
    (hEss : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      W.objects.prop T x →
      ∃ w : G.X.toSchPseudofunctor.obj T, Nonempty ((φ.left.app T).toFunctor.obj w ≅ x)) :
    StackInGroupoids.Hom.IsFiberwiseEquiv (W.liftOverStack φ h).left := by
  exact closedSubstack_lift_isFiberwiseEquiv W φ.left h hFull hFaith hEss

end HodgeAtoms.Stack
