module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The cup square of a complex cohomology class pairs with a rational homology class
through the mixed Kronecker pairing; if the pairing value is nonzero the class is nonzero. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class.cup_degree.pairing_zero"]
theorem cupDegreePairingZero (T : TopCat.{0})
    (α : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (μ : AlgebraicTopology.Singular.Homology ℚ T 4)
    (h : mixedKroneckerPairing ℂ T 4
      (T.singularCup ℂ (λ_ _).inv (λ_ _).hom 2 2 4 rfl α α) μ ≠ 0) :
    α ≠ 0 := by
  intro hα
  apply h
  rw [hα]
  simp

end HodgeAtoms
