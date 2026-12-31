module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport a contraction between chosen Cartesian presentations to the standard
two-fibre products, retaining its projection and the comparison with the given map. -/
theorem forgettingSquareTransport
    {B C B' C' : SchPseudofunctor.{0}}
    (q : C ⟶ B) (i : C ⟶ B') (q' : C' ⟶ B')
    (X : TwoCartesianSquare q' i) (Y : TwoCartesianSquare q q)
    (r : X.apex ⟶ Y.apex) (e : r ≫ Y.fst ≅ X.snd) :
    let x := TauCeti.Stack.twoFiberProduct.lift q' i X.fst X.snd X.comm
    let y := TauCeti.Stack.twoFiberProduct.lift q q Y.fst Y.snd Y.comm
    ∃ R : TauCeti.Stack.twoFiberProduct q' i ⟶ TauCeti.Stack.twoFiberProduct q q,
      Nonempty (R ≫ TauCeti.Stack.twoFiberProduct.fst q q ≅
        TauCeti.Stack.twoFiberProduct.snd q' i) ∧
      Nonempty (x ≫ R ≅ r ≫ y) := by
  intro x y
  let a := TauCeti.Stack.twoFiberProduct.snd q' i
  let b := TauCeti.Stack.twoFiberProduct.fst q q
  let hx : ∀ T, (x.app T).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    have h := X.isEquivalence T
    have hc : Pseudofunctor.StrongTrans.isoApp X.comm ⟨T⟩ =
        ⟨X.comm.hom.as.app ⟨T⟩, X.comm.inv.as.app ⟨T⟩,
          congrArg (fun m => m.as.app ⟨T⟩) X.comm.hom_inv_id,
          congrArg (fun m => m.as.app ⟨T⟩) X.comm.inv_hom_id⟩ :=
      Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom X.comm ⟨T⟩)
    rw [hc] at h
    exact h
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence x
  let f := r ≫ y
  let ha : x ≫ a ≅ X.snd :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd q' i X.fst X.snd X.comm
  let hb : y ≫ b ≅ Y.fst :=
    TauCeti.Stack.twoFiberProduct.liftCompFst q q Y.fst Y.snd Y.comm
  let h : f ≫ b ≅ x ≫ a :=
    (α_ r y b) ≪≫ whiskerLeftIso r hb ≪≫ e ≪≫ ha.symm
  refine ⟨E.inv ≫ f, ⟨?_⟩, ⟨?_⟩⟩
  · exact (α_ E.inv f b) ≪≫ whiskerLeftIso E.inv h ≪≫
      (α_ E.inv x a).symm ≪≫ whiskerRightIso E.counit a ≪≫ (λ_ a)
  · exact (α_ x E.inv f).symm ≪≫ whiskerRightIso E.unit.symm f ≪≫ (λ_ f)

end HodgeAtoms.Stack
