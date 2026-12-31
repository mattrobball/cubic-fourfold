module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Toric charts at scheme points

A toric chart at a point of a scheme over an arbitrary base scheme `S` records an open
neighborhood containing that point, a toric variety over `S`, and an étale morphism over `S`
from the open subscheme. This is data for an individual point and does not assert that every
point admits such a chart.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/-- A toric chart at the arbitrary scheme point `p` of a scheme `W` over a base scheme `S`:
an open of `W` containing `p`, its associated open subscheme, a toric variety over `S`,
and an étale morphism over `S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_chart"]
structure HodgeAtoms.ToricChartAtPoint
    {S : Scheme.{u}}
    (W : Over S)
    (p : W.left) where
  /-- An open subscheme of `W` containing the specified point. -/
  V : W.left.Opens
  p_mem_V : p ∈ V
  /-- The toric variety over `S` receiving the étale chart. -/
  X : HodgeAtoms.ToricVarietyOver S
  /-- The morphism from the open neighborhood to the toric variety. -/
  eta : V.toScheme ⟶ X.X.left
  /-- The chart morphism is a morphism over `S`. -/
  eta_over_base : eta ≫ X.X.hom = V.ι ≫ W.hom
  /-- The chart morphism is étale. -/
  eta_etale : Etale eta
