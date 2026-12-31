module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.AlgebraicGeometry.Sites.Representability

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- An algebraic space presheaf is a sheaf for the Zariski topology. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_of_affine_local_finite_scheme.representable.zariski_sheaf"]
theorem finite_scheme_of_affine_local_finite_scheme_representable_zariskiSheaf
    {F : SchemePresheaf.{u}} (hF : IsAlgebraicSpace F) :
    Presheaf.IsSheaf Scheme.zariskiTopology F := by
  have htop : Scheme.zariskiTopology ≤ Scheme.fppfTopology := by
    rw [Scheme.zariskiTopology_eq]
    change (Scheme.zariskiPrecoverage.toPretopology).toGrothendieck ≤
      Scheme.fppfPrecoverage.toGrothendieck
    rw [Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck
      (J := Scheme.zariskiPrecoverage)]
    exact Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage
  have hF' : Presieve.IsSheaf Scheme.fppfTopology F :=
    (CategoryTheory.isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F).mp hF.isSheaf
  have hZar' : Presieve.IsSheaf Scheme.zariskiTopology F :=
    Presieve.isSheaf_of_le F htop hF'
  exact (CategoryTheory.isSheaf_iff_isSheaf_of_type Scheme.zariskiTopology F).mpr hZar'

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
