module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- Push a fixed sum of component classes along a factorization of the curve map. -/
theorem pushforward_componentSum_of_comp
    {X : Scheme.{0}} {b : X ⟶ Spec (.of ℂ)} {Yo Zo : Over (Spec (.of ℂ))}
    {f : Over.mk b ⟶ Yo} {f' : Over.mk b ⟶ Zo} (j : Yo ⟶ Zo) {N : Scheme.{0}} {ν : N ⟶ (Over.mk b).left}
    [hN : AlgebraicGeometry.IsNoetherian N]
    (hW : ∀ W : irreducibleComponents N,
      let D : Over (Spec (.of ℂ)) := Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      SmoothOfRelativeDimension 1 D.hom ∧ IsProjective D.hom ∧ ConnectedSpace D.left)
    {d : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Yo)}
    {d' : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Zo)}
    (hd :
      let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
        Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      let i (W : irreducibleComponents N) : D W ⟶ Over.mk b :=
        Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
      d = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f)
        (∑ᶠ W, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
            (Classical.choose (@integral_complex_fundamental_class 1 (D W)
              (hW W).1 (hW W).2.1 (hW W).2.2)))))
    (hd' :
      let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
        Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      let i (W : irreducibleComponents N) : D W ⟶ Over.mk b :=
        Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
      d' = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f')
        (∑ᶠ W, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
            (Classical.choose (@integral_complex_fundamental_class 1 (D W)
              (hW W).1 (hW W).2.1 (hW W).2.2)))))
    (h : f' = f ≫ j) :
    d' = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) d := by
  subst f'
  refine hd'.trans ?_
  rw [Functor.map_comp, IntegralKronecker.integralHomologyMap_comp, AddMonoidHom.comp_apply]
  exact congrArg (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j)) hd.symm

end HodgeAtoms
