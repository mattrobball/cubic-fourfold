module

public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Let `l : X ⟶ Y` be a map of stacks and `v : V ⟶ Y` a surjective chart over which `l` becomes a
nonempty disjoint union of copies of `V`. If `Y` has a point, then `X` has a geometric point. -/
theorem bigJFixed_split_point {S : Scheme.{0}} {X Y : StackOver S}
    [Nonempty (StackPoints Y.X)] (l : StackOver.Hom X Y) (I : Type) [Nonempty I]
    {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Y.X)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v) (rep : SpaceRep l.left v)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk rep.toBase)) :
    Nonempty (GeometricPoint X.X) := by
  have hY : Nonempty (GeometricPoint Y.X) := by
    by_contra h
    exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint Y.X h).false
      (Classical.arbitrary (StackPoints Y.X))
  obtain ⟨P⟩ := hY
  let _ : Field P.K := P.instField
  obtain ⟨R, π, hπ⟩ := hs.2.2 _ P.point
  have hsurj : Surjective (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  obtain ⟨w, -⟩ := hsurj.surj (IsLocalRing.closedPoint P.K)
  let r : π.U ⟶ V := yoneda.preimage (π.a ≫ R.toSource)
  obtain ⟨E⟩ := split
  let σ : yoneda.obj (∐ fun _ : I => V) ⟶ rep.space := E.hom.left
  let c : rep.space.obj (op V) := σ.app (op V) (Sigma.ι (fun _ : I => V) (Classical.arbitrary I))
  by_contra h
  exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint X.X h).false
    (StackPoints.ofObj ((rep.equiv (op V)).obj
      (show ULift.{1} (Discrete (rep.space.obj (op V))) from ⟨⟨c⟩⟩)).fst (r w))

end HodgeAtoms.Stack
