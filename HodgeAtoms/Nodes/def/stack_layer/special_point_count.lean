module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.AlgebraicGeometry.Normalization

/-!
# The number of special points on the normalization at a point of a curve

For a pointed prestable family and a point `η` of its total space, this counts the points of the
relative normalization of `Spec κ(η) ⟶ C` that lie over a non-smooth point of the family or over
a marking. At the generic point of a component of a geometric fibre, this is the special-point
count in the stability condition `PrestableMap.IsStableMap`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

noncomputable section

universe u

/-- The number of points `x` of the relative normalization `ν : Ñ ⟶ C` of `Spec κ(η) ⟶ C` such
that `ν x` is outside the smooth locus of `C ⟶ T` or lies on a marking (`Set.ncard`, so `0` when
this set is infinite). -/
@[blueprint "def.stack_layer.special_point_count"]
def specialPointCount {T : Scheme.{u}} {n : ℕ} (C : PointedPrestableFamily T n)
    (η : C.total) : ℕ :=
  let f := C.total.fromSpecResidueField η
  {x : f.normalization | f.fromNormalization x ∉ C.toBase.smoothLocus ∨
    ∃ i : Fin n, f.fromNormalization x ∈ Set.range (C.marking i)}.ncard

end

end HodgeAtoms
