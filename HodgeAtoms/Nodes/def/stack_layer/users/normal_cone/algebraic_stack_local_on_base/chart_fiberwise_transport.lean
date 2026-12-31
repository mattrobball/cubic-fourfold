module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representation of the 2-fibre product of a cospan transports along a strong
transformation between 2-fibre products whose components are equivalences: the representing
algebraic space is unchanged and each comparison functor is composed with the corresponding
component. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.chart_fiberwise_transport"]
theorem chart_fiberwise_transport {F G F' G' : SchPseudofunctor.{u}}
    {f : F.StrongTrans G} {f' : F'.StrongTrans G'} {T T' : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {t' : (schemeStack T').toSchPseudofunctor.StrongTrans G'}
    (R : SpaceRep f' t')
    (e : TauCeti.Stack.twoFiberProduct.{u + 1, u} f' t' ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)
    (he : ∀ b : Scheme.{u}ᵒᵖ, (e.app ⟨b⟩).toFunctor.IsEquivalence) :
    ∃ (S : SpaceRep f t) (hspace : S.space = R.space),
      ∀ b : Scheme.{u}ᵒᵖ,
        (hspace ▸ S.equiv b) = R.equiv b ⋙ (e.app ⟨b⟩).toFunctor := by
  let S : SpaceRep f t := {
    space := R.space
    isAlgebraicSpace := R.isAlgebraicSpace
    equiv := fun b => R.equiv b ⋙ (e.app ⟨b⟩).toFunctor
    isEquivalence := fun b =>
      @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) (he b)
    naturality := fun {b b'} u =>
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (R.naturality u) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (R.equiv b)
          (CategoryTheory.Cat.Hom.toNatIso (e.naturality u.toLoc)) ≪≫
        (Functor.associator _ _ _).symm }
  refine ⟨S, rfl, ?_⟩
  intro b
  rfl

end HodgeAtoms.Stack
