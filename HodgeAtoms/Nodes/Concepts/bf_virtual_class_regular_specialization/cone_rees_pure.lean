module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.extended_rees_special_fibre_pure_dimension

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_height
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_dimension
public import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointGeneralizing
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open LaurentPolynomial TauCeti


/-- Taking the extended Rees algebra raises pure dimension by one
and preserves finite generation over the original ring. -/
theorem coneSpecialization_reesPure {k R : Type} [Field k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] (J : Ideal R) {d : ℕ}
    (hR : IsPureDimensional d (PrimeSpectrum R)) :
    Algebra.FiniteType R J.extendedReesAlgebra ∧
      IsPureDimensional (d + 1) (PrimeSpectrum J.extendedReesAlgebra) := by
  let t := extendedReesAlgebra.param J
  have ht := extendedReesAlgebra.param_coe J
  let A := extendedReesAlgebra J
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let : Algebra k A := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans ‹_›
    (extendedReesAlgebra.finiteType J (IsNoetherian.noetherian J))
  have : Algebra.FiniteType k (Polynomial R) :=
    Algebra.FiniteType.trans ‹Algebra.FiniteType k R› inferInstance
  have hlam : IsPureDimensional (d + 1) (PrimeSpectrum (LaurentPolynomial R)) :=
    (localizationAway_isPureDimensional_iff (k := k) (S := LaurentPolynomial R)
      (Polynomial.X : Polynomial R) Polynomial.X_mem_nonZeroDivisors (d + 1)).mpr
      (polynomial_isPureDimensional hR)
  let := (extendedReesAlgebra J).val.toRingHom.toAlgebra
  obtain ⟨hreg, hloc⟩ := extendedReesAlgebra.invert_parameter J t ht
  have hpure := (localizationAway_isPureDimensional_iff (k := k) t hreg (d + 1)).mp hlam
  exact ⟨(extendedReesAlgebra.finiteType J (IsNoetherian.noetherian J)).equiv
      (extendedReesAlgebra.invertEquiv J),
    (Homeomorph.isPureDimensional_iff (PrimeSpectrum.homeomorphOfRingEquiv
      (extendedReesAlgebra.invertEquiv J).toRingEquiv)).mp hpure⟩

end HodgeAtoms.Stack
