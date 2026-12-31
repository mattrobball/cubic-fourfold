module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- If the virtual class vanishes in every degree, the primary correlator is zero. -/
@[blueprint "primary_correlator_zero_of_virtual_class_zero"]
theorem primaryCorrelator_eq_zero_of_virtualFundamentalClass_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : ∀ k : ℤ, virtualFundamentalClass Y n β k = 0) :
    primaryCorrelator Y n β = 0 := by
  unfold primaryCorrelator
  dsimp only
  split
  · rfl
  · rename_i d hd
    refine MultilinearMap.ext fun γ => ?_
    simp only [h, map_zero, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      _root_.zero_apply]
    rfl

end HodgeAtoms
