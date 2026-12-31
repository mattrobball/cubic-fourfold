module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Topology.Sober
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.Topology.Sober
public section

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A point of an étale scheme over a locally Noetherian scheme is generic whenever its image
is generic. -/
@[blueprint "scheme_etale_generic_point_lift"]
theorem schemeEtaleGenericPointLift
    {A C : Scheme.{u}} (hA : IsLocallyNoetherian A)
    (u : C ⟶ A) (hu : AlgebraicGeometry.Etale u)
    {a : A} (ha : a ∈ genericPoints A)
    {c : C} (huc : u c = a) : c ∈ genericPoints C := by
  apply TauCeti.mem_genericPoints_iff.mpr
  intro z hzc
  have hza : u z = a := by
    apply TauCeti.mem_genericPoints_iff.mp ha
    simpa [huc] using hzc.map u.continuous
  letI : AlgebraicGeometry.Etale u := hu
  haveI : AlgebraicGeometry.LocallyQuasiFinite u := by infer_instance
  have hDiscrete : _root_.IsDiscrete (u ⁻¹' ({a} : Set A)) :=
    u.isDiscrete_preimage_singleton a
  exact _root_.IsDiscrete.eq_of_specializes hDiscrete hzc
    (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hza))
    (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr huc))

end HodgeAtoms.Stack
