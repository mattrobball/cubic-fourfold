module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedSquare
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjectiveLocalization

public section

open CategoryTheory CategoryTheory.Limits

universe wA wA' wB wB' vA vA' vB vB' uA uA' uB uB' wG wG'

namespace HodgeAtoms.Stack

/-- An invertible square of an additive functor with an exact functor descends to an
isomorphism of total right derived functors when the exact functor preserves
K-injective complexes. Exactness instances and the existence of the two total right
derived functors are hypotheses, so they are not synthesized from a larger statement. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.derived_square_kInjective"]
theorem derivedSquareIsoOfKInjective
    {A : Type uA} [Category.{vA} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
    [HasDerivedCategory.{wA} A]
    {A' : Type uA'} [Category.{vA'} A'] [Abelian A'] [IsGrothendieckAbelian.{wG'} A']
    [HasDerivedCategory.{wA'} A']
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
    {B' : Type uB'} [Category.{vB'} B'] [Abelian B'] [HasDerivedCategory.{wB'} B']
    (F : A ⥤ B) [F.Additive] (F' : A' ⥤ B') [F'.Additive]
    (E : A ⥤ A') [E.Additive] (E' : B ⥤ B') [E'.Additive]
    [hELim : PreservesFiniteLimits E] [hECol : PreservesFiniteColimits E]
    [hE'Lim : PreservesFiniteLimits E'] [hE'Col : PreservesFiniteColimits E']
    [hRF : (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    [hRF' : (F'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A' (ComplexShape.up ℤ))]
    (c : F ⋙ E' ≅ E ⋙ F')
    (hK : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      CochainComplex.IsKInjective
        ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :
    IsIso (Stacks.Homology.DerivedSquare.derivedSquare c.hom) := by
  refine Stacks.Homology.DerivedSquare.isIso_derivedSquare_of_isIso c.hom ?_
  intro I hI
  have : CochainComplex.IsKInjective
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := hK I hI
  exact Stacks.Cohomology.Localization.derivedUnit_isIsoOnKInjective
    (F'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (Stacks.Homology.DerivedSquare.totalRightDerived F')
    (Stacks.Homology.DerivedSquare.totalRightDerivedUnit F')
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)

end HodgeAtoms.Stack
