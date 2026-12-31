module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_sum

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

/-- An isomorphism invariant additive on triangles of perfect complexes of amplitude in degrees minus one and zero. -/
def bigJFixed_amplitude_rank : Prop :=
  (∀ {A B : D[Q]}, (A ≅ B) → r A = r B) ∧ r 0 = 0 ∧
  ∀ {A B C : D[Q]} {i : A ⟶ B} {j : B ⟶ C} {k : C ⟶ A⟦(1 : ℤ)⟧},
    Triangle.mk i j k ∈ distTriang _ →
    PerfectAmplitudeComplex Q hQ A → PerfectAmplitudeComplex Q hQ B →
    PerfectAmplitudeComplex Q hQ C → r B = r A + r C

end HodgeAtoms.Stack
