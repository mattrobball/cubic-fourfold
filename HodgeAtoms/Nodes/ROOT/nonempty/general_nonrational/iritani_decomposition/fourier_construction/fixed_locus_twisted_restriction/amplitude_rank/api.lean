module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.amplitude_rank
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.amplitude_rank

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open scoped ZeroObject
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

variable {Q : StackInGroupoids.{0}}
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable (hQ : IsDeligneMumford Q) (r : D[Q] → ℤ)

/-- The isomorphism, zero and triangle laws for the rank on two-term perfect complexes. -/
theorem bigJFixed_amplitude_rank_iff :
    bigJFixed_amplitude_rank hQ r ↔
    (∀ {A B : D[Q]}, (A ≅ B) → r A = r B) ∧ r 0 = 0 ∧
    ∀ {A B C : D[Q]} {i : A ⟶ B} {j : B ⟶ C} {k : C ⟶ A⟦(1 : ℤ)⟧},
      Triangle.mk i j k ∈ distTriang _ →
      PerfectAmplitudeComplex Q hQ A → PerfectAmplitudeComplex Q hQ B →
      PerfectAmplitudeComplex Q hQ C → r B = r A + r C := Iff.rfl

end HodgeAtoms.Stack
