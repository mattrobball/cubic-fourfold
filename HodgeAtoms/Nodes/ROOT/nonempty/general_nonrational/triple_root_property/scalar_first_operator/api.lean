module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- On a pure tensor with coefficient one, the scalar-first Euler operator interchanges
the factors in the value of the original Euler operator. -/
theorem scalarFirstEulerOperator_one_tmul
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ) (hφ hunit hdeg2 hdeg)
    (L : ℕ) (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (x : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :
    scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
        (1 ⊗ₜ[ℂ] x) =
      TensorProduct.comm ℂ _ _
        (restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
          (x ⊗ₜ[ℂ] 1)) := by
  rfl

end HodgeAtoms
