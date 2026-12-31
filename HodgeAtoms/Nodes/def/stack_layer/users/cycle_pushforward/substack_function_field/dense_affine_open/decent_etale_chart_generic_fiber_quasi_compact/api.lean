module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_etale_chart_generic_fiber_quasi_compact
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_etale_chart_generic_fiber_quasi_compact

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A scheme whose presheaf of points has a compact space of points is quasi-compact. -/
theorem compactSpace_scheme_of_compactSpace_points (Y : Scheme.{u})
    (h : CompactSpace (Points (yoneda.obj Y))) : CompactSpace Y :=
  compactSpace_of_compactSpace_points Y h

/-- Compactness of the space of points passes across an isomorphism of presheaves. -/
theorem compactSpace_points_of_presheafIso {A B : SchemePresheaf.{u}} (e : A ≅ B)
    (h : CompactSpace (Points A)) : CompactSpace (Points B) :=
  compactSpace_points_of_iso e h

end HodgeAtoms.Stack
