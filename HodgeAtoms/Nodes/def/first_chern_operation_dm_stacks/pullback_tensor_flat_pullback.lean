module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- First Chern operation of the tensor of a flat pullback with a line bundle, applied to a
pulled-back class: the pullback of the first Chern operation of the first factor plus the
first Chern operation of the second factor. -/
theorem firstChernChowOperation_tensor_flatPullback
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (r : ℕ) (hr : IsPureRelativeDimensionDMStacks g.left r)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (N : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) N]
    (m : ℤ) (γ : rationalChowGroup Y.X m) :
    let toCommX := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).hom
    let fromCommX := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv
    let Lp := rationalSectionPullbackTarget g.left hX.1 hY.1 L
    let TP := TauCeti.SheafOfModules.tensorProduct
      (structureSheafCommRing X.X.toSchPseudofunctor) (toCommX.obj Lp) (toCommX.obj N)
    let LN := fromCommX.obj TP
    ∀ [TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor) Lp]
      [TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.X.toSchPseudofunctor)) (toCommX.obj Lp)]
      [TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.X.toSchPseudofunctor)) (toCommX.obj N)]
      [TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor) LN],
      firstChernChowOperation X hX LN (m + (r : ℤ))
          (rationalChowFlatPullback hX hY g hg r hr m γ) =
        cast (congrArg (fun l : ℤ => rationalChowGroup X.X l)
            (by omega : (m - 1) + (r : ℤ) = m + (r : ℤ) - 1))
          (rationalChowFlatPullback hX hY g hg r hr (m - 1)
            (firstChernChowOperation Y hY L m γ)) +
        firstChernChowOperation X hX N (m + (r : ℤ))
          (rationalChowFlatPullback hX hY g hg r hr m γ) := by
  intro toCommX fromCommX Lp TP LN hLp hLp' hN' hLN
  have hadd := firstChernChowOperation_tensor_additivity (K := K) X hX Lp N (m + (r : ℤ))
  have happ := congrArg (fun f : rationalChowGroup X.X (m + (r : ℤ)) →ₗ[ℚ]
      rationalChowGroup X.X ((m + (r : ℤ)) - 1) =>
      f (rationalChowFlatPullback hX hY g hg r hr m γ)) hadd
  rw [happ, LinearMap.add_apply]
  exact congrArg (fun z => z + firstChernChowOperation X hX N (m + (r : ℤ))
    (rationalChowFlatPullback hX hY g hg r hr m γ))
    (firstChow_flatPullback hX hY g hg r hr L m γ)

end HodgeAtoms.Stack
