module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.chain_level_coefficient_change_public.singularChainCoefficientChange
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.chain_level_coefficient_change_public.singularChainCoefficientChange

/-!
# Chain-level change of coefficients from `ℤ` to `ℂ`

For a topological space `X`, the singular chain complex `C_*(X;ℤ)` maps to the
restriction of scalars along `Int.castRingHom ℂ` of `C_*(X;ℂ)`. In each degree the map is
induced on the coproduct summands indexed by the same singular simplex `σ` by the cast
`ℤ → ℂ`. It is a chain map and it is natural in `X`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.Singular
open scoped Simplicial

noncomputable section

namespace HodgeAtoms



/-- Chain-level change of coefficients from `ℤ` to `ℂ`. For every topological space `X`, the
map `singularChainCoefficientChange X` sends the summand of a singular simplex `σ` to the
summand of the same `σ` by the cast `ℤ → ℂ`; it commutes with the alternating-face
differential; and it is natural in `X` for every continuous map. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.chain_level_coefficient_change"]
theorem singularChainCoefficientChange_spec :
    (∀ (X : TopCat.{0}) (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋k⦌),
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ (singularChainCoefficientChange X).f k =
        ModuleCat.unitToRestrictScalars (Int.castRingHom ℂ) ≫ (ModuleCat.restrictScalars (Int.castRingHom ℂ)).map
          ((TopCat.toSSet.obj X).ιChainComplex σ)) ∧
    (∀ (X : TopCat.{0}) (i j : ℕ),
      (singularChainCoefficientChange X).f i ≫
          (((ModuleCat.restrictScalars (Int.castRingHom ℂ)).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj (SingularChainComplex ℂ X)).d i j =
        (SingularChainComplex ℤ X).d i j ≫ (singularChainCoefficientChange X).f j) ∧
    (∀ (X Y : TopCat.{0}) (f : X ⟶ Y),
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f ≫
          singularChainCoefficientChange Y =
        singularChainCoefficientChange X ≫
          ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).mapHomologicalComplex
            (ComplexShape.down ℕ)).map
              (((singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ)).map f)) := by
  refine ⟨?_, fun X i j => (singularChainCoefficientChange X).comm i j, ?_⟩
  · intro X k σ
    rw [singularChainCoefficientChange.eq_def]
    exact X.ιChainComplex_restrictScalarsChainMap_f (Int.castRingHom ℂ)
      (ModuleCat.unitToRestrictScalars (Int.castRingHom ℂ)) σ
  · intro X Y f
    rw [singularChainCoefficientChange.eq_def X, singularChainCoefficientChange.eq_def Y]
    exact TopCat.restrictScalarsChainMap_naturality (Int.castRingHom ℂ)
      (ModuleCat.unitToRestrictScalars (Int.castRingHom ℂ)) f

end HodgeAtoms
