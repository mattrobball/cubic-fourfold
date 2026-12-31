module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

/-!
# Integral-to-rational coefficient map on singular cohomology
-/

public section

namespace HodgeAtoms

/-- Let `X` be a topological space whose carrier is in universe 0 (a small topological space).
The coefficient homomorphism
`H^n(X;ℤ) → H^n(X;ℚ)` induced by `ℤ ↪ ℚ`. In degree `n` an integral cochain
`f : C_n(X;ℤ) → ℤ` goes to the rational cochain `C_n(X;ℚ) → ℚ` whose value on each singular
simplex `σ` is the image of `f(σ)` in `ℚ`. This is postcomposition with `ℤ ↪ ℚ` followed by the
canonical identification of rational-valued cochains on integral chains with rational cochains.
These maps commute with the coboundaries and pass to cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1"]
noncomputable def integralToRationalCohomology (X : TopCat.{0}) (n : ℕ) :
    AlgebraicTopology.Singular.Cohomology ℤ X n →+
      AlgebraicTopology.Singular.Cohomology ℚ X n :=
  (cochainModelComparison ℚ X n).inv.hom.toAddMonoidHom.comp
    ((integralCoefficientMap X n).hom.toAddMonoidHom.comp
      (cochainModelComparison ℤ X n).hom.hom.toAddMonoidHom)

end HodgeAtoms
