module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The degree of a finite scheme fibre over a field-valued point, measured
by the dimension of its algebra of global functions over the field. -/
@[blueprint "stack_finite_point_fiber_degree"]
noncomputable def finitePointFiberDegree {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X) : ℕ :=
  if h : ∃ (R : SpaceRep p t) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) then
    let R := h.choose
    let e := h.choose_spec.choose_spec.choose
    let g := yoneda.preimage (e.hom ≫ R.toBase)
    g.finrank (IsLocalRing.closedPoint F)
  else 0

end HodgeAtoms.Stack
