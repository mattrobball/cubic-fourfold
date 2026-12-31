module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import Mathlib.Topology.Order.WithTop

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms.Stack

/-- The virtual dimension computed using any witness of the target's smooth relative dimension. -/
theorem gwVirtualDimension_eq
    (Y : SmoothProjectiveComplexVariety) (N : ℕ) [SmoothOfRelativeDimension N Y.structureMap]
    (n : ℕ) (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    gwVirtualDimension Y n β =
      (N : ℤ) + (tangentFirstChernClass Y.over N).2.2 β + (n : ℤ) - 3 := by
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  have hN : hd.choose = N := by
    have hdim := SmoothOfRelativeDimension.orderKrullDim_eq_complex
      (f := Y.structureMap) (d := hd.choose)
    have hdimN := SmoothOfRelativeDimension.orderKrullDim_eq_complex
      (f := Y.structureMap) (d := N)
    exact_mod_cast hdim.symm.trans hdimN
  have hChern (d d' : ℕ) [SmoothOfRelativeDimension d Y.over.hom]
      [SmoothOfRelativeDimension d' Y.over.hom] (h : d = d') :
      (tangentFirstChernClass Y.over d).2.2 β = (tangentFirstChernClass Y.over d').2.2 β := by
    subst d'
    rfl
  change (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + (n : ℤ) - 3 = _
  rw [hChern hd.choose N hN, hN]

/-- In negative virtual dimension the primary correlator is the zero multilinear map. -/
theorem primaryCorrelator_eq_zero_of_virtualDimension_neg
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : gwVirtualDimension Y n β < 0) :
    primaryCorrelator Y n β = 0 := by
  apply MultilinearMap.ext
  intro γ
  rw [_root_.zero_apply]
  exact primaryCorrelator_eq_zero_of_neg Y n β h γ

end HodgeAtoms.Stack
