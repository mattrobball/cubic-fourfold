module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representation of the 2-fibre product of one morphism transports to an equivalent
2-fibre product of another morphism. -/
@[blueprint "normalization_morphism_proper.finite_separated.representable.space_representation_transport"]
theorem spaceRep_of_representableWith_equivalence {F G F' G' : SchPseudofunctor.{u}}
    {f : F ⟶ G} {f' : F' ⟶ G'} {T T' : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G}
    {t' : (schemeStack T').toSchPseudofunctor ⟶ G'}
    (hrep : Nonempty (SpaceRep f' t'))
    (e : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} f' t') (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)) :
    Nonempty (SpaceRep f t) := by
  obtain ⟨R⟩ := hrep
  have he : ∀ b : Scheme.{u}ᵒᵖ, (e.hom.app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    have η := Iso.mk (e.unit.hom.as.app ⟨b⟩) (e.unit.inv.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) e.unit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨b⟩) e.unit.inv_hom_id)
    have ε := Iso.mk (e.counit.hom.as.app ⟨b⟩) (e.counit.inv.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) e.counit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨b⟩) e.counit.inv_hom_id)
    apply Functor.IsEquivalence.mk' (e.inv.app ⟨b⟩).toFunctor
    · simpa using CategoryTheory.Cat.Hom.toNatIso η
    · simpa using CategoryTheory.Cat.Hom.toNatIso ε
  refine ⟨{
    space := R.space
    isAlgebraicSpace := R.isAlgebraicSpace
    equiv := fun b => R.equiv b ⋙ (e.hom.app ⟨b⟩).toFunctor
    isEquivalence := fun b =>
      @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) (he b)
    naturality := fun {b b'} u =>
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (R.naturality u) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (R.equiv b)
          (CategoryTheory.Cat.Hom.toNatIso (e.hom.naturality u.toLoc)) ≪≫
        (Functor.associator _ _ _).symm
  }⟩

end HodgeAtoms.Stack
