module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_chart
public import Mathlib.Basic.Complex.Basic

/-!
# Toroidal charts

A toroidal chart at a point consists of the existing toric chart and the condition that
its inverse image of the existing dense torus is exactly the part of the chart lying in
`U`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- The existing toric chart is toroidal for `U` when the inverse image of its dense
 torus is precisely the intersection of `U` with the chart neighborhood. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_chart"]
structure HodgeAtoms.ToroidalChartAtPoint
    (W : Over 𝐒)
    [IsIntegral W.left]
    [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom]
    (U : W.left.Opens)
    (p : W.left) where
  /-- The already specified toric chart at `p`. -/
  chart : HodgeAtoms.ToricChartAtPoint W p
  /-- On the chart neighborhood, membership in `U` is equivalent to landing in the
  existing torus image of the toric variety. -/
  torus_preimage : ∀ x : chart.V.toScheme,
    chart.V.ι.base x ∈ U ↔ chart.eta.base x ∈ Set.range chart.X.embedding.left
