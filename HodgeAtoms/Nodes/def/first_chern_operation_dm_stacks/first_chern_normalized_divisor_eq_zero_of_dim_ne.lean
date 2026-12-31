module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_eq_zero_of_dim_ne

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Vanishing of the normalized section divisor in the wrong dimension: if `W` does not have
dimension `d + 1` (with `0 ≤ d`), then the degree-`d` normalized section divisor of a nonzero
rational section `s` of an invertible sheaf `F` on `W` is zero, for every normalization `a`. -/
@[blueprint "first_chern_normalized_divisor_eq_zero_of_dim_ne"]
theorem firstChernNormalizedDivisor_eq_zero_of_dim_ne
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (a : normalizationDatum Y W) (d : ℤ) (hd : 0 ≤ d)
    (hdim : W.dimension ≠ WithBot.some (Int.toNat (d + 1) : ℕ∞)) :
    firstChernNormalizedDivisor Y W hWDM F hFInv s hs a d = 0 := by
  have key : ∀ (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf a.source.X.toSchPseudofunctor) M]
      (t : rationalSection a.source.X M)
      (ht : t ≠ zeroRationalSection a.source.X M),
      sectionDivisor Y W a M t ht d = 0 := by
    intro M _ t ht
    ext i
    have hDdim : i.val.dimension = WithBot.some (Int.toNat (d + 1 - 1) : ℕ∞) := by
      simpa using i.2.1
    have hord := sectionOrder_eq_zero_of_dim_ne Y W a M t ht (d + 1) (by omega) hdim
      i.val hDdim
    simp [sectionDivisor, hord]
  exact @key _ (isInvertible_rationalSectionPullbackTarget
      (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
      a.sourceWhole.isDeligneMumford hWDM F hFInv) _ _

end HodgeAtoms.Stack
