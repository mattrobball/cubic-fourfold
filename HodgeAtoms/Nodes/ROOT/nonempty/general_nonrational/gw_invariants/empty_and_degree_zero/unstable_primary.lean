module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.primary_correlator_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism

public section

open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- With fewer than three markings there is no degree-zero stable map, so the moduli stack
has no points, its virtual class vanishes, and the degree-zero primary correlator is zero.
Proved directly from emptiness, not via `empty_and_degree_zero`. -/
theorem primaryCorrelator_eq_zero_of_unstable
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : n < 3) :
    primaryCorrelator Y n 0 = 0 := by
  have hNoFamily : IsEmpty ((degreeStableMapProperty Y n 0).prop
      ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩).FullSubcategory :=
    degreeZero_unstable_no_complex_family Y n hn
  have hPoints : IsEmpty (StackPoints (stableMapDMRealization Y n 0).X) :=
    stableMap_points_empty_of_no_complex_family Y n 0 hNoFamily
  have hVirtual : ∀ k : ℤ, virtualFundamentalClass Y n 0 k = 0 := fun k => by
    have := rationalChowGroup_subsingleton_of_isEmpty (stableMapDMRealization Y n 0).X k
    exact Subsingleton.elim _ _
  exact primaryCorrelator_eq_zero_of_virtualFundamentalClass_zero Y n 0 hVirtual

end HodgeAtoms
