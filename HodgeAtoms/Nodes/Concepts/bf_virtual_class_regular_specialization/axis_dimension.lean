module

public import StacksFrontier.AlgebraicGeometry.Chow.RegularImmersionCodimension
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
import StacksFrontier.AlgebraicGeometry.Chow.TameSymbolComparison.Arrows

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace HodgeAtoms.Stack

/-- A proper closed axis has dimension at most one more than a point
of ambient codimension two lying on it. -/
theorem regularSpecialization_axisDimension (C : Stacks.Chow.ChowSituation.{0})
    {Y A : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (p : Y ⟶ C.S)
    [LocallyOfFiniteType p] (i : A ⟶ Y) [IsClosedImmersion i]
    (hproper : genericPoint Y ∉ Set.range i) (z : A) (hz : coheight (i z) = 2) :
    ∀ t : A, Stacks.Chow.relativeDimension C.dimensionFunction (i ≫ p) t ≤
      Stacks.Chow.relativeDimension C.dimensionFunction (i ≫ p) z + 1 := by
  intro t
  rw [Stacks.Chow.relativeDimension_comp_closedImmersion,
    Stacks.Chow.relativeDimension_comp_closedImmersion]
  have h := Stacks.Chow.relativeDimension_eq_sub_of_coheight C p (i z) _
    (fun y _ => Stacks.Chow.relativeDimension_le_of_specializes C p (genericPoint_specializes y))
    (genericPoint_specializes _) rfl (n := 2) (by simpa using hz)
  have ht := Stacks.Chow.relativeDimension_lt_of_specializes C p (genericPoint_specializes (i t))
    (fun he => hproper ⟨t, he.symm⟩)
  omega

end HodgeAtoms.Stack
