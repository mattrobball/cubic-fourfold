module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a morphism from a category-valued pseudofunctor on schemes to a presheaf of sets,
viewed as a discrete pseudofunctor, the scheme test of the relative diagonal is represented
by the relative isomorphism space of the two components: the representation of the pullback
of the diagonal along `t` can be taken on the isomorphism space of any representation of
the pair `(a, b)` of components, with the same projection to `h_T`. Discreteness of the
target fibres makes compatibility over the target automatic. -/
@[blueprint "HodgeAtoms.Stack.relativeDiagonalTest_algSpace"]
theorem relativeDiagonalTest_algSpace {X : SchPseudofunctor.{u}} {M : SchemePresheaf.{u}}
    (p : X.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M))
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} p p))
    (S : SpaceRep (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p)
      (t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p)) :
    ∃ R : SpaceRep (relativeStackDiagonal.{u, u + 1} p) t,
      IsAlgebraicSpace R.space ∧ IsAlgebraicSpace S.isomSpace ∧
      ∃ e : R.space ≅ S.isomSpace, e.hom ≫ S.isomToBase = R.toBase := by
  obtain ⟨eA, eB, hcompat⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1} p p X).1 (𝟙 _) (𝟙 _) (Iso.refl _))
  simp only [Iso.refl_hom, Category.comp_id] at hcompat
  let a := t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p
  let b := t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p
  have hS := relativeDiagonalTest_isomSpace_algebraic S
  -- The equalizer already imposes the same test point on the two components.
  have hcomp (W : Scheme.{u}ᵒᵖ) (z : S.isomSpace.obj W) :
      let source := (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W z⟩⟩
      let g : W.unop ⟶ T := S.isomToBase.app W z
      (⟨source.fst, source.snd, (p.app ⟨W⟩).toFunctor.mapIso source.iso⟩ :
        CategoricalPullback ((a ≫ p).app ⟨W⟩).toFunctor ((b ≫ p).app ⟨W⟩).toFunctor) =
        ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso⟩ := by
    let source := (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W z⟩⟩
    have hdiag : source.fst = source.snd := by
      apply ULift.ext
      apply Discrete.ext
      have heq := ConcreteCategory.congr_hom
        (NatTrans.congr_app (equalizer.condition S.toSource S.toBase) W) z
      exact heq
    change (⟨source.fst, source.snd, (p.app ⟨W⟩).toFunctor.mapIso source.iso⟩ :
      CategoricalPullback ((a ≫ p).app ⟨W⟩).toFunctor ((b ≫ p).app ⟨W⟩).toFunctor) =
      ⟨source.snd, source.snd, ((t.app ⟨W⟩).toFunctor.obj source.snd).iso⟩
    revert hdiag
    generalize source = c
    rcases c with ⟨f, g, τ⟩
    intro h
    dsimp only at h
    subst f
    congr 1
    ext
    exact Subsingleton.elim _ _
  obtain ⟨R, hspace, hbase⟩ :=
    relativeDiagonalTest_of_isomSubspace p (relativeStackDiagonal p) eA eB hcompat T t S
      S.isomSpace (𝟙 _) S.isomToBase hS (Category.id_comp _) (fun _ => fun _ _ h => h)
      (fun W z => hcomp W z)
      (fun _ _ _ x _ _ => ⟨x, rfl⟩)
  exact ⟨R, R.isAlgebraicSpace, hS, eqToIso hspace, hbase⟩

end HodgeAtoms.Stack
