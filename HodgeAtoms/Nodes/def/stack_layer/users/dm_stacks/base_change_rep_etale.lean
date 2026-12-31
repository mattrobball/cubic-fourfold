module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a representable étale morphism is representable étale: the first
projection from the 2-fibre product with `g` is representable étale. -/
@[blueprint "def.stack_layer.users.dm_stacks.base_change_rep_etale"]
theorem isRepresentableEtale_twoFiberProduct_fst {X Y Y' : SchPseudofunctor.{u}}
    {f : X.StrongTrans Y} (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hY' : IsGroupoidValued Y') (g : Y'.StrongTrans Y) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f) := by
  obtain ⟨hX, _, ht⟩ := (isRepresentableWith_iff _).mp hf
  refine (isRepresentableWith_iff _).mpr ⟨?_, hY', fun T t => ?_⟩
  · intro T
    refine ⟨fun {x y} k => ?_⟩
    exact (CategoricalPullback.isIso_iff _ _ k).mpr
      ⟨(hY' T).all_isIso k.fst, (hX T).all_isIso k.snd⟩
  · obtain ⟨R, hR⟩ := ht T (t.vcomp g)
    -- Interchange, paste the two pullbacks, and interchange again. TauCeti
    -- supplies all three strong transformations and their fibre equivalences.
    let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f
    let s := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} π t
    let p := TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g f t
    let r := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (t.vcomp g) f
    let σ := s ≫ p ≫ r
    let _ : ∀ b, (σ.app b).toFunctor.IsEquivalence := fun b =>
      @Functor.isEquivalence_trans _ _ _ _ _ _ (s.app b).toFunctor
        ((p.app b).toFunctor ⋙ (r.app b).toFunctor)
        (TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} π t b)
        (@Functor.isEquivalence_trans _ _ _ _ _ _ (p.app b).toFunctor (r.app b).toFunctor
          (TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app.{u + 1, u}
            g f t b)
          (TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} (t.vcomp g) f b))
    let e := σ.equivalenceOfIsEquivalence
    let R' : SpaceRep π t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ (e.inv.app ⟨b⟩).toFunctor
        isEquivalence := fun b => by
          have := R.isEquivalence b
          have : (e.inv.app ⟨b⟩).toFunctor.IsEquivalence := by
            rw [σ.equivalenceOfIsEquivalence_inv_app]
            exact (σ.app ⟨b⟩).toFunctor.asEquivalence.isEquivalence_inverse
          exact Functor.isEquivalence_trans _ _
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) _ ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b) (Cat.Hom.toNatIso (e.inv.naturality u.toLoc)) ≪≫
            (Functor.associator _ _ _).symm }
    -- The counit identifies the two projections into the discrete scheme fibre.
    have hbase : R'.toBase = R.toBase := by
      ext b x
      have k : (σ.app ⟨b⟩).toFunctor.obj (R'.objOf x) ⟶ R.objOf x :=
        (e.counit.hom.as.app ⟨b⟩).toNatTrans.app (R.objOf x)
      have kt : (R'.objOf x).snd ⟶ (R.objOf x).snd := k.snd
      exact (R'.toBase_app b x).trans
        ((Pseudofunctor.ofPresheaf.eq_of_hom kt).trans (R.toBase_app b x).symm)
    exact ⟨R', hbase.symm ▸ hR⟩

end HodgeAtoms.Stack
