module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- L0: the sum of the integral fundamental classes of the irreducible components of a
normalization of a nodal curve over `Spec ℂ` does not depend on which proofs of the component
properties are used. -/
theorem nodalCurveFundamentalSum_proof_irrel
    {X : Scheme.{0}} {b : X ⟶ Spec (.of ℂ)}
    {N : Scheme.{0}} {ν : N ⟶ (Over.mk b).left}
    [hN : AlgebraicGeometry.IsNoetherian N]
    (hW hW' : ∀ W : irreducibleComponents N,
      let D : Over (Spec (.of ℂ)) := Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      SmoothOfRelativeDimension 1 D.hom ∧ IsProjective D.hom ∧ ConnectedSpace D.left) :
    (let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
        Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
     let i (W : irreducibleComponents N) : D W ⟶ Over.mk b :=
        Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
     ∑ᶠ W, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W))
       ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
         (Classical.choose (@integral_complex_fundamental_class 1 (D W)
           (hW W).1 (hW W).2.1 (hW W).2.2)))) =
    (let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
        Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
     let i (W : irreducibleComponents N) : D W ⟶ Over.mk b :=
        Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
     ∑ᶠ W, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W))
       ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
         (Classical.choose (@integral_complex_fundamental_class 1 (D W)
           (hW' W).1 (hW' W).2.1 (hW' W).2.2)))) := by
  rw [proof_irrel hW hW']

end HodgeAtoms
