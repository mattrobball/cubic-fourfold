module
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom.api
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_lift_of_fully_faithful.two_cell
import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
open Bicategory

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism between two maps into a product of stacks over a scheme is given by a
pair of isomorphisms between their two projections, and both projections are prescribed. -/
theorem bigJFixed_cartesian_cell {S : Scheme.{0}} {X Y P : StackOver S}
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    {V : StackInGroupoids.{0}} (η θ : V.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor)
    (cx : (η ≫ x.left : V.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ θ ≫ x.left)
    (cy : (η ≫ y.left : V.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ θ ≫ y.left) :
    ∃ c : η ≅ θ, whiskerRightIso c (x.left : P.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) = cx ∧
      whiskerRightIso c (y.left : P.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) = cy := by
  obtain ⟨e, he⟩ := xy.exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{1, 0} X.toBase Y.toBase x.left y.left e
  let fx := TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} X.toBase Y.toBase x.left y.left e
  let fy := TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} X.toBase Y.toBase x.left y.left e
  have uniq {a b : V.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
      (m n : a ⟶ b) : m = n := by
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext t
    exact hom_schemeFibre_eq _ _
  let e₁ := α_ η L _ ≪≫ whiskerLeftIso η fx ≪≫ cx ≪≫ whiskerLeftIso θ fx.symm ≪≫ (α_ θ L _).symm
  let e₂ := α_ η L _ ≪≫ whiskerLeftIso η fy ≪≫ cy ≪≫ whiskerLeftIso θ fy.symm ≪≫ (α_ θ L _).symm
  let E := TauCeti.Stack.twoFiberProduct.isoMk X.toBase Y.toBase e₁ e₂ (uniq _ _)
  obtain ⟨c, hc⟩ := exists_iso_of_postcomp_iso L
    (fun T => have : (L.app T).toFunctor.IsEquivalence := he T.as
      Functor.FullyFaithful.ofFullyFaithful (L.app T).toFunctor) η θ E
  have hL : c.hom ▷ L = E.hom := by
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext t
    rw [Pseudofunctor.StrongTrans.whiskerRight_as_app]
    exact hc T t
  have h₁ : c.hom ▷ L ▷ TauCeti.Stack.twoFiberProduct.fst.{1, 0} X.toBase Y.toBase = e₁.hom := by
    rw [hL]
    exact TauCeti.Stack.twoFiberProduct.homMk_whiskerRight_fst _ _ _ _ (uniq _ _)
  have h₂ : c.hom ▷ L ▷ TauCeti.Stack.twoFiberProduct.snd.{1, 0} X.toBase Y.toBase = e₂.hom := by
    rw [hL]
    exact TauCeti.Stack.twoFiberProduct.homMk_whiskerRight_snd _ _ _ _ (uniq _ _)
  refine ⟨c, ?_, ?_⟩
  · apply Iso.ext
    have ex := whisker_exchange c.hom fx.hom
    rw [whiskerRight_comp, h₁] at ex
    rw [← cancel_epi (η ◁ fx.hom)]
    refine ex.trans ?_
    simp [e₁]
  · apply Iso.ext
    have ex := whisker_exchange c.hom fy.hom
    rw [whiskerRight_comp, h₂] at ex
    rw [← cancel_epi (η ◁ fy.hom)]
    refine ex.trans ?_
    simp [e₂]

end HodgeAtoms.Stack
