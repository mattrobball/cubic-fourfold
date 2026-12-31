module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration

@[expose] public section

/-- A smooth integral morphism over the complex point has one global relative dimension: there
is a natural number `n` for which it is smooth of relative dimension `n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child2"]
theorem existsSmoothRelativeDimension
    (X : CategoryTheory.Over (AlgebraicGeometry.Spec ↧ℂ))
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.Smooth X.hom] :
    ∃ n : ℕ, Nonempty (AlgebraicGeometry.SmoothOfRelativeDimension n X.hom) := by
  exact ⟨TopologicalSpace.dim X.left, ⟨inferInstance⟩⟩
