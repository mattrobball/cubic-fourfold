module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.Concepts.two_fibre_product_change_of_base_cartesian
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Stacks.CategoryTheory.Limits.CategoricalPullback

universe u

/-- Changing the bottom map by a 2-isomorphism preserves the square with the
specified pasted commutativity cell. -/
theorem exists_cartesianSquareCell_changeBase
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g g' : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T} (s : TwoCartesianSquareAt f g k q)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := T.toSchPseudofunctor) (G := S.toSchPseudofunctor)) g g') :
    ∃ t : TwoCartesianSquareAt f g' k q, cartesianSquareCell t = cartesianSquareCell s ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q e := by
  have original {A : SchPseudofunctor.{u}} (Q : TwoCartesianSquare f g)
      (i : A ⟶ X.toSchPseudofunctor) (j : A ⟶ T.toSchPseudofunctor)
      (ha : Q.apex = A) (hi : HEq Q.fst i) (hj : HEq Q.snd j)
      (b : Scheme.{u}ᵒᵖ) :
      (squareComparison (i.app ⟨b⟩).toFunctor (j.app ⟨b⟩).toFunctor
        (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (TwoCartesianSquareAt.mk Q ha hi hj).comm ⟨b⟩))).IsEquivalence := by
    subst A
    cases eq_of_heq hi
    cases eq_of_heq hj
    rw [TwoCartesianSquareAt.comm_mk_self]
    exact Q.isEquivalence b
  let cell := cartesianSquareCell s ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q e
  have transfer (b : Scheme.{u}ᵒᵖ) :
      (squareComparison (k.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor
        (f.app ⟨b⟩).toFunctor (g'.app ⟨b⟩).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩))).IsEquivalence := by
    have h := original s.square k q s.apex_eq s.fst_heq s.snd_heq b
    rw [TwoCartesianSquareAt.mk_eq, ← cartesianSquareCell_eq_comm] at h
    let t := LocallyDiscrete.mk b
    let eb := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e t)
    refine (isEquivalence_squareComparison_iff_of_transfer
      (k.app t).toFunctor (q.app t).toFunctor (f.app t).toFunctor (g.app t).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell s) t))
      (q.app t).toFunctor (f.app t).toFunctor (g'.app t).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t))
      (𝟭 _) (𝟭 _) (q.app t).toFunctor.rightUnitor (f.app t).toFunctor.rightUnitor
      ((g'.app t).toFunctor.leftUnitor ≪≫ eb.symm ≪≫
        (g.app t).toFunctor.rightUnitor.symm) ?_).mp h
    intro x
    refine (toNatIso_isoApp_hom_app cell t x).trans ?_
    have old := toNatIso_isoApp_hom_app (cartesianSquareCell s) t x
    have bottom := toNatIso_isoApp_hom_app e t ((q.app t).toFunctor.obj x)
    refine Eq.trans (congrArg₂ (· ≫ ·) old bottom).symm ?_
    simp [eb]
  let Q : TwoCartesianSquare f g' := {
    isGroupoidValued_source := s.square.isGroupoidValued_source
    isGroupoidValued_target := s.square.isGroupoidValued_target
    isGroupoidValued_base := s.square.isGroupoidValued_base
    apex := Y.toSchPseudofunctor
    fst := k
    snd := q
    comm := cell
    isEquivalence := transfer }
  refine ⟨TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl, ?_⟩
  exact (cartesianSquareCell_eq_comm _).trans
    (TwoCartesianSquareAt.comm_mk_self Q rfl HEq.rfl HEq.rfl)

end HodgeAtoms.Stack
