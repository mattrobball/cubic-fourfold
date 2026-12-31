module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The coefficient of the degree-`d` section divisor at an integral closed substack `D` of
dimension `d` is the rational cast of the section order `ord_D(s)`. -/
theorem sectionDivisor_apply
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (d : ℤ)
    (i : {D : IntegralClosedSubstack a.source //
      D.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) :
    sectionDivisor Y W a M s hs d i = (sectionOrder Y W a M s hs i.val : ℚ) := by
  simp [sectionDivisor]

/-- If the orders of two nonzero rational sections of invertible sheaves on the normalization
source differ by a factor `k` at every integral closed substack, then their degree-`d` section
divisors differ by the same factor. -/
theorem sectionDivisor_smul_of_orders
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M₁ M₂ : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M₁]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M₂]
    (s₁ : rationalSection a.source.X M₁)
    (hs₁ : s₁ ≠ zeroRationalSection a.source.X M₁)
    (s₂ : rationalSection a.source.X M₂)
    (hs₂ : s₂ ≠ zeroRationalSection a.source.X M₂)
    (d : ℤ) (k : ℕ)
    (hord : ∀ D : IntegralClosedSubstack a.source,
      sectionOrder Y W a M₂ s₂ hs₂ D = (k : ℤ) * sectionOrder Y W a M₁ s₁ hs₁ D) :
    sectionDivisor Y W a M₂ s₂ hs₂ d = (k : ℚ) • sectionDivisor Y W a M₁ s₁ hs₁ d := by
  classical
  ext i
  simp only [sectionDivisor_apply, Finsupp.smul_apply, hord, Int.cast_mul,
    Int.cast_natCast, smul_eq_mul]

end HodgeAtoms.Stack.IntegralSubstack