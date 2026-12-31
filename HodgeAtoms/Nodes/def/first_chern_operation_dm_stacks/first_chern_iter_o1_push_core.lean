module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».chow.chow_iso_push_pull
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_iter_iso_chow

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Core of the rank-one Segre identity: for a flat proper isomorphism `f : X → Y` of relative
dimension 0, pushforward along `f` of the `e`-fold iterate of an invertible sheaf on `X` that is
isomorphic to a signed dual of the pullback of a line bundle on `Y` recovers the signed iterate
on `Y`. -/
@[blueprint "first_chern_iter_o1_push_core"]
theorem firstChernIterO1_push_core
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y)
    (hfFlat : IsFlatMorphismDMStacks f.left)
    (hfDim : IsPureRelativeDimensionDMStacks f.left 0)
    (hfProper : IsProperMorphismDMStacks hX hY f)
    (hfIso : IsIso f.left)
    {O1 : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor)}
    [instO1 : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) O1]
    {L' : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor)}
    [instL' : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L']
    {Lp : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor)}
    [instLp : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) Lp]
    {L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)}
    [instL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (eIso : O1 ≅ L')
    (e : ℕ)
    (hSign : ∀ (k : ℤ) (δ : rationalChowGroup X.X k),
      firstChernChowOperationIter X hX L' e k δ =
        ((-1 : ℚ) ^ e) • firstChernChowOperationIter X hX Lp e k δ)
    (m : ℤ) (γ : rationalChowGroup Y.X m)
    (hPB : cast (congrArg (rationalChowGroup X.X) (show m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) by omega))
        (firstChernChowOperationIter X hX Lp e (m + ((0 : ℕ) : ℤ))
          ((rationalChowFlatPullback hX hY f hfFlat 0 hfDim m) γ)) =
      cast (congrArg (rationalChowGroup X.X) (show m - (e : ℤ) + ((0 : ℕ) : ℤ) = m - (e : ℤ) by simp))
        ((rationalChowFlatPullback hX hY f hfFlat 0 hfDim (m - (e : ℤ)))
          (firstChernChowOperationIter Y hY L e m γ))) :
    cast (congrArg (rationalChowGroup Y.X)
        (show m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) by omega))
      (chowProperPushforward K (m + ((0 : ℕ) : ℤ) - (e : ℤ)) hX hY f hfProper
        (firstChernChowOperationIter X hX O1 e (m + ((0 : ℕ) : ℤ))
          ((rationalChowFlatPullback hX hY f hfFlat 0 hfDim m) γ))) =
    ((-1 : ℚ) ^ e) • firstChernChowOperationIter Y hY L e m γ := by
  have hIterIso := firstChernIter_iso_chow X hX O1 L' eIso e (m + ((0 : ℕ) : ℤ))
  let pull : rationalChowGroup Y.X m →ₗ[ℚ]
      rationalChowGroup X.X (m + ((0 : ℕ) : ℤ)) :=
    rationalChowFlatPullback hX hY f hfFlat 0 hfDim m
  have heqA : m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) := by omega
  have heqB : m - (e : ℤ) + ((0 : ℕ) : ℤ) = m - (e : ℤ) := by simp
  have hpushcast : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup X.X a),
      chowProperPushforward K b hX hY f hfProper
        (cast (congrArg (rationalChowGroup X.X) h) x) =
      cast (congrArg (rationalChowGroup Y.X) h)
        (chowProperPushforward K a hX hY f hfProper x) := by
    intro a b h x
    cases h
    rfl
  have hfEquiv : f.left.IsFiberwiseEquiv := by
    haveI := hfIso
    rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have h1iso := Pseudofunctor.StrongTrans.isoApp
      (eqToIso (IsIso.inv_hom_id f.left)) ⟨Opposite.op T⟩
    have h2iso := Pseudofunctor.StrongTrans.isoApp
      (eqToIso (IsIso.hom_inv_id f.left)) ⟨Opposite.op T⟩
    exact Functor.IsEquivalence.mk'
      (((CategoryTheory.inv f.left).app ⟨Opposite.op T⟩).toFunctor)
      (by exact (Cat.Hom.toNatIso h2iso).symm)
      (by exact Cat.Hom.toNatIso h1iso)
  have hPP := chowIso_push_pull hX hY f hfFlat hfDim hfProper hfEquiv (m - (e : ℤ))
    (firstChernChowOperationIter Y hY L e m γ)
  have hsmulcast : ∀ {a b : ℤ} {x : rationalChowGroup Y.X a} (h : a = b) (c : ℚ),
      cast (congrArg (rationalChowGroup Y.X) h) (c • x) =
      c • cast (congrArg (rationalChowGroup Y.X) h) x := by
    intro a b x h c
    cases h
    rfl
  have hcore : cast (congrArg (rationalChowGroup Y.X) heqA)
        (chowProperPushforward K (m + ((0 : ℕ) : ℤ) - (e : ℤ)) hX hY f hfProper
          (firstChernChowOperationIter X hX Lp e (m + ((0 : ℕ) : ℤ)) (pull γ))) =
      firstChernChowOperationIter Y hY L e m γ := by
    have h1 : chowProperPushforward K (m - (e : ℤ)) hX hY f hfProper
          (cast (congrArg (rationalChowGroup X.X) heqA)
            (firstChernChowOperationIter X hX Lp e (m + ((0 : ℕ) : ℤ)) (pull γ))) =
        chowProperPushforward K (m - (e : ℤ)) hX hY f hfProper
          (cast (congrArg (rationalChowGroup X.X) heqB)
            (rationalChowFlatPullback hX hY f hfFlat 0 hfDim (m - (e : ℤ))
              (firstChernChowOperationIter Y hY L e m γ))) :=
      congrArg _ hPB
    have h2 := hpushcast (a := m + ((0 : ℕ) : ℤ) - (e : ℤ)) (b := m - (e : ℤ))
      heqA
      (firstChernChowOperationIter X hX Lp e (m + ((0 : ℕ) : ℤ)) (pull γ))
    have h3 := hpushcast (a := m - (e : ℤ) + ((0 : ℕ) : ℤ)) (b := m - (e : ℤ))
      heqB
      (rationalChowFlatPullback hX hY f hfFlat 0 hfDim (m - (e : ℤ))
        (firstChernChowOperationIter Y hY L e m γ))
    exact h2.symm.trans (h1.trans (h3.trans hPP))
  have hstep : firstChernChowOperationIter X hX O1 e (m + ((0 : ℕ) : ℤ)) (pull γ) =
      ((-1 : ℚ) ^ e) • firstChernChowOperationIter X hX Lp e (m + ((0 : ℕ) : ℤ)) (pull γ) := by
    have hstep0 : firstChernChowOperationIter X hX O1 e (m + ((0 : ℕ) : ℤ)) (pull γ) =
        firstChernChowOperationIter X hX L' e (m + ((0 : ℕ) : ℤ)) (pull γ) := by
      rw [hIterIso]
    rw [hstep0]
    exact hSign (m + ((0 : ℕ) : ℤ)) (pull γ)
  have hstep2 : chowProperPushforward K (m + ((0 : ℕ) : ℤ) - (e : ℤ)) hX hY f hfProper
      (firstChernChowOperationIter X hX O1 e (m + ((0 : ℕ) : ℤ)) (pull γ)) =
    ((-1 : ℚ) ^ e) • chowProperPushforward K (m + ((0 : ℕ) : ℤ) - (e : ℤ)) hX hY f hfProper
      (firstChernChowOperationIter X hX Lp e (m + ((0 : ℕ) : ℤ)) (pull γ)) := by
    rw [hstep]
    exact map_smul _ _ _
  have hFinal : cast (congrArg (rationalChowGroup Y.X)
        (show m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) by omega))
      (chowProperPushforward K (m + ((0 : ℕ) : ℤ) - (e : ℤ)) hX hY f hfProper
        (firstChernChowOperationIter X hX O1 e (m + ((0 : ℕ) : ℤ)) (pull γ))) =
      ((-1 : ℚ) ^ e) • firstChernChowOperationIter Y hY L e m γ := by
    rw [hstep2]
    rw [hsmulcast heqA (((-1 : ℚ) ^ e))]
    exact congrArg _ hcore
  exact hFinal

end HodgeAtoms.Stack
