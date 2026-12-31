module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If every representation of a base change of one morphism of stacks has proper projection, then
so does every representation of the 2-fibre product of a base change of another morphism that is
equivalent to it over `h_T`, i.e. by an equivalence whose 1-morphism, followed by the projection to
`h_T`, is isomorphic to the projection to `h_T`. -/
@[blueprint "normalization_morphism_proper.finite_separated.proper_projection.representation_transport"]
theorem forall_isProperHom_toBase_of_equivalence {F G F' G' : SchPseudofunctor.{u}}
    {f : F ⟶ G} {f' : F' ⟶ G'} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {t' : (schemeStack T).toSchPseudofunctor.StrongTrans G'}
    (e : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} f' t')
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t))
    (eT : e.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' t')
    (hrep : ∀ R' : SpaceRep f' t', IsProperHom R'.toBase) :
    ∀ R : SpaceRep f t, IsProperHom R.toBase := by
  intro R
  -- the inverse equivalence also lies over `h_T`
  let eT' : e.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' t' ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t :=
    Bicategory.whiskerLeftIso e.inv eT.symm ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso e.counit _ ≪≫ λ_ _
  have he : ∀ b : Scheme.{u}ᵒᵖ, (e.inv.app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    have η := Iso.mk (e.unit.hom.as.app ⟨b⟩) (e.unit.inv.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) e.unit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨b⟩) e.unit.inv_hom_id)
    have ε := Iso.mk (e.counit.hom.as.app ⟨b⟩) (e.counit.inv.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) e.counit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨b⟩) e.counit.inv_hom_id)
    apply Functor.IsEquivalence.mk' (e.hom.app ⟨b⟩).toFunctor
    · simpa using (CategoryTheory.Cat.Hom.toNatIso ε).symm
    · simpa using (CategoryTheory.Cat.Hom.toNatIso η).symm
  -- transport `R` along the inverse equivalence
  let R' : SpaceRep f' t' :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ (e.inv.app ⟨b⟩).toFunctor
      isEquivalence := fun b =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) (he b)
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b)
            (CategoryTheory.Cat.Hom.toNatIso (e.inv.naturality u.toLoc)) ≪≫
          (Functor.associator _ _ _).symm }
  have hbase : R'.toBase = R.toBase := by
    ext b x
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
      ((eT'.hom.as.app ⟨b⟩).toNatTrans.app
        ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)))
  rw [← hbase]
  exact hrep R'

end HodgeAtoms.Stack
