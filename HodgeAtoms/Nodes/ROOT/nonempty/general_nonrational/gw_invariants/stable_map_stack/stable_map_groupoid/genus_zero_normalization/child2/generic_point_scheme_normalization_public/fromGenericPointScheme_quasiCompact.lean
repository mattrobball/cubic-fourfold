module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Coproduct
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Normalization.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u

/-- The generic-point scheme of a Noetherian scheme is quasi-compact over it. -/
theorem fromGenericPointScheme_quasiCompact (D : Scheme.{u}) [IsNoetherian D] :
    QuasiCompact D.fromGenericPointScheme := by
  have : Finite (genericPoints D) :=
    (genericPoints.finite finite_irreducibleComponents_of_isNoetherian).to_subtype
  infer_instance

/-- The generic-point scheme of a Noetherian scheme is quasi-separated over it. -/
theorem fromGenericPointScheme_quasiSeparated (D : Scheme.{u}) [IsNoetherian D] :
    QuasiSeparated D.fromGenericPointScheme := by
  have : Finite (genericPoints D) :=
    (genericPoints.finite finite_irreducibleComponents_of_isNoetherian).to_subtype
  infer_instance


end HodgeAtoms
