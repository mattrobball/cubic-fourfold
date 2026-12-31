module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import Mathlib.Analysis.CStarAlgebra.Classes

public section

open CategoryTheory

namespace HodgeAtoms

/-- The complex oriented Gysin map is zero above the source dimension, for an
arbitrary dimension difference. -/
@[blueprint "betti_oriented_gysin_eq_zero_of_lt"]
theorem bettiOrientedGysinPushforward_eq_zero_of_lt
    (d x : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (m t : ℕ) (hshift : m + x = t + d) (hm : d < m) :
    bettiOrientedGysinPushforward ℂ d x D X oD oX j m t hshift = 0 := by
  apply LinearMap.ext
  intro α
  simp only [bettiOrientedGysinPushforward, complexOrientedGysinPushforward,
    complexOrientedGysinPushforwardNat,
    dite_eq_left (show 0 ≤ (m : ℤ) by omega),
    dite_eq_left (show 0 ≤ (m : ℤ) - ((d : ℤ) - (x : ℤ)) by omega),
    dite_eq_right (show ¬ (m : ℤ).toNat ≤ d by omega),
    LinearMap.comp_zero, LinearMap.zero_comp, LinearMap.zero_apply]

end HodgeAtoms
