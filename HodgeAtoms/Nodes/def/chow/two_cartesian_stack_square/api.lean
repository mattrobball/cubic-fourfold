module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import all HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The invertible 2-cell of a 2-Cartesian square of stacks in groupoids exists:
an isomorphism `top.vcomp right ≅ left.vcomp bottom` in the hom-category of
strong transformations, transported from the commutativity iso of the
underlying `TwoCartesianSquare` along the apex equality and the heterogeneous
equalities of the projections. -/
theorem IsTwoCartesian.twoCell {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian top left right bottom) :
    Nonempty (@Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (top.vcomp right) (left.vcomp bottom)) := by
  obtain ⟨sq, hapex, hfst, hsnd⟩ := hsq
  exact ⟨(TwoCartesianSquareAt.mk sq hapex hfst hsnd).comm⟩

/-- A two-Cartesian square supplies a commutativity cell for which its comparison
with TauCeti's two-fibre product is an equivalence on every test scheme. -/
theorem IsTwoCartesian.exists_lift_isEquivalence {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian top left right bottom) :
    ∃ cell : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (top.vcomp right) (left.vcomp bottom),
      ∀ b : AlgebraicGeometry.Scheme.{u}ᵒᵖ,
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
          right bottom top left cell).app ⟨b⟩).toFunctor.IsEquivalence := by
  have hextract : ∀ (P : SchPseudofunctor.{u})
      (k : P ⟶ B.toSchPseudofunctor) (l : P ⟶ C.toSchPseudofunctor)
      (sq : TwoCartesianSquare right bottom)
      (ha : sq.apex = P) (hf : HEq sq.fst k) (hs : HEq sq.snd l),
      ∃ cell : @Iso (P ⟶ D.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (k ≫ right) (l ≫ bottom),
        ∀ b : AlgebraicGeometry.Scheme.{u}ᵒᵖ,
          ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
            right bottom k l cell).app ⟨b⟩).toFunctor.IsEquivalence := by
    intro P k l sq ha hf hs
    subst P
    cases eq_of_heq hf
    cases eq_of_heq hs
    refine ⟨sq.comm, fun b => ?_⟩
    have hc := sq.isEquivalence b
    have hi : Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩ =
        Iso.mk (sq.comm.hom.as.app ⟨b⟩) (sq.comm.inv.as.app ⟨b⟩)
          (congrArg (fun m => m.as.app ⟨b⟩) sq.comm.hom_inv_id)
          (congrArg (fun m => m.as.app ⟨b⟩) sq.comm.inv_hom_id) := by
      apply Iso.ext
      exact Pseudofunctor.StrongTrans.isoApp_hom _ _
    rw [hi] at hc
    exact hc
  obtain ⟨sq, ha, hf, hs⟩ := hsq
  exact hextract _ top left sq ha hf hs

end HodgeAtoms.Stack

