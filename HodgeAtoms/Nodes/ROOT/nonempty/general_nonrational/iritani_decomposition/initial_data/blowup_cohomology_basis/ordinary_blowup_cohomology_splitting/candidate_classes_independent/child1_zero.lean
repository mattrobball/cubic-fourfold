module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import Mathlib.Analysis.CStarAlgebra.Classes

public section

open CategoryTheory

namespace HodgeAtoms

/-- The degree-two complex Gysin map is zero above the source dimension. -/
@[blueprint "betti_divisor_gysin_zero"]
theorem bettiDivisorGysin_eq_zero
    (d x : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (hx : x = d + 2) (m : ℕ) (hm : d < m) :
    bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) (by omega) = 0 := by
  subst x
  apply LinearMap.ext
  intro α
  simp only [bettiOrientedGysinPushforward, complexOrientedGysinPushforward,
    complexOrientedGysinPushforwardNat,
    dite_eq_left (show 0 ≤ (m : ℤ) by omega),
    dite_eq_left (show 0 ≤ (m : ℤ) - ((d : ℤ) - ((d + 2 : ℕ) : ℤ)) by omega),
    dite_eq_right (show ¬ (m : ℤ).toNat ≤ d by omega),
    LinearMap.comp_zero, LinearMap.zero_comp]

end HodgeAtoms
