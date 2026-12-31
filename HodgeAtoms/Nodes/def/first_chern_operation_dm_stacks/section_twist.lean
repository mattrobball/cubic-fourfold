module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The correction term for a twist can be computed on integral generators. -/
theorem firstChern_section_twist_of_integral
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (hpure : IsPureRelativeDimensionDMStacks q.left 1)
    (s : StackOver.Hom Y X) (hs : IsProperMorphismDMStacks hY hX s)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (M N : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) M]
    [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) N]
    (e : let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).hom
         let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv
         let P := rationalSectionPullbackTarget q.left hX.1 hY.1 L
         M ≅ fromComm.obj (TauCeti.SheafOfModules.tensorProduct
           (structureSheafCommRing X.X.toSchPseudofunctor) (toComm.obj P) (toComm.obj N)))
    (k : ℤ)
    (hcap : ∀ W : IntegralClosedSubstack Y,
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) → 0 ≤ k →
      firstChernChowOperation X hX N (k + 1)
          (rationalChowFlatPullback hX hY q hq 1 hpure k
            (closedSubstackFundamentalChowClass Y hY W.W k)) =
        rationalChowReindex (X := X.X) (by omega : k = k + 1 - 1)
          (chowProperPushforward K k hY hX s hs
            (closedSubstackFundamentalChowClass Y hY W.W k)))
    (α : rationalChowGroup Y.X k) :
    cast (congrArg (rationalChowGroup X.X) (by omega : k + 1 - 1 = k))
        (firstChernChowOperation X hX M (k + 1)
          (rationalChowFlatPullback hX hY q hq 1 hpure k α)) =
      cast (congrArg (rationalChowGroup X.X) (by omega : k - 1 + 1 = k))
        (rationalChowFlatPullback hX hY q hq 1 hpure (k - 1)
          (firstChernChowOperation Y hY L k α)) +
      chowProperPushforward K k hY hX s hs α := by
  let A := (firstChernChowOperation X hX N (k + 1)).comp
    (rationalChowFlatPullback hX hY q hq 1 hpure k)
  let B := (rationalChowReindex (X := X.X) (by omega : k = k + 1 - 1)).comp
    (chowProperPushforward K k hY hX s hs)
  have hab : A = B := by
    apply rationalChowGroup_linearMap_ext hY k
    rintro ⟨W, hw⟩
    rw [← closedSubstackFundamentalChowClass_eq_quotient_single hY W k hw]
    exact hcap W hw.1 hw.2
  have hc := DFunLike.congr_fun hab α
  dsimp only [A, B, LinearMap.comp_apply] at hc
  let P := rationalSectionPullbackTarget q.left hX.1 hY.1 L
  let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).hom
  let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv
  let T := fromComm.obj (TauCeti.SheafOfModules.tensorProduct
    (structureSheafCommRing X.X.toSchPseudofunctor) (toComm.obj P) (toComm.obj N))
  have hP := isInvertible_rationalSectionPullbackTarget q.left hX.1 hY.1 L hL
  have hPc := isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).hom P (hM := hP)
  have hNc := isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).hom N (hM := hN)
  have hT : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) T :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{u + 1, u + 1, u + 1}
      (R := structureSheaf X.X.toSchPseudofunctor) (M := M) (N := T) e
  have ht : firstChernChowOperation X hX T (k + 1)
        (rationalChowFlatPullback hX hY q hq 1 hpure k α) =
      cast (congrArg (rationalChowGroup X.X) (by omega : k - 1 + 1 = k + 1 - 1))
        (rationalChowFlatPullback hX hY q hq 1 hpure (k - 1)
          (firstChernChowOperation Y hY L k α)) +
      firstChernChowOperation X hX N (k + 1)
        (rationalChowFlatPullback hX hY q hq 1 hpure k α) :=
    @firstChernChowOperation_tensor_flatPullback K _ X Y hX hY q hq 1 hpure L hL N hN k α
    hP hPc hNc hT
  rw [firstChernChowOperation_iso X hX M T e, ht, hc]
  rw [← rationalChowReindex_apply (X := X.X) (by omega : k + 1 - 1 = k), map_add]
  simp only [rationalChowReindex_apply, cast_cast, cast_eq]

end HodgeAtoms.Stack
