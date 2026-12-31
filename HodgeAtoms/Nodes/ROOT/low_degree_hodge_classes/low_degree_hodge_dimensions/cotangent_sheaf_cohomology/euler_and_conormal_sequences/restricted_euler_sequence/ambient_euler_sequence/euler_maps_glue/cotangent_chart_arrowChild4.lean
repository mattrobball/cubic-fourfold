module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild2
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild3
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits

/-- The chart Euler map out of the free sheaf on `{i | i ≠ j}`, sending basis vector `i` to the column `(eᵢ - uᵢⱼ eⱼ) ℓⱼ` in the sum of six native `𝒪(-1)` restrictions. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.child4"]
def cotangentChartLocalArrow (j : Fin 6) :=
  Sigma.desc (fun i : {i : Fin 6 // i ≠ j} =>
    eqToHom (private_decl% (chartUnitEq j)) ≫ cotangentChartColumn j i)

end
