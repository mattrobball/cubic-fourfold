module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

@[expose] public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a coherent action by applying the group homomorphism to each arrow label. -/
@[blueprint "coherent_action_restriction"]
def CoherentGroupPresheafAction.restrictGroup {C : Type u} [Category.{v} C]
    {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) :
    CoherentGroupPresheafAction H F where
  action := (Grothendieck.map
    (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp A.action
  restrict := by
    have h : H.singleObjSection.toFunctor ⋙ Grothendieck.map
        (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) =
        G.singleObjSection.toFunctor := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro a b f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      refine Grothendieck.ext _ _ rfl ?_
      rw [eqToHom_refl, Category.id_comp]
      have hl := CategoryTheory.Functor.singleObjFiber_map_whiskerRight
        (F := H) (F' := G) (𝟭 Cᵒᵖ) (show (𝟭 Cᵒᵖ) ⋙ H ⟶ G from ρ)
        (H.singleObjSection.toFunctor.map f)
      simp only [CategoryTheory.Functor.singleObjFiber_def] at hl
      refine hl.trans ?_
      convert map_one (ρ.app b).hom using 1
    refine Eq.trans ?_ A.restrict
    rw [← h]
    simp only [Pseudofunctor.comp, PrelaxFunctor.comp]
    congr 1
    all_goals
      funext
      apply Iso.ext
      simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso, Functor.mapIso_hom,
        PrelaxFunctor.mapFunctor, PrelaxFunctorStruct.comp]
      rw [← A.action.toPrelaxFunctor.map₂_comp_assoc]
      congr 2
      exact Subsingleton.elim _ _


end HodgeAtoms
