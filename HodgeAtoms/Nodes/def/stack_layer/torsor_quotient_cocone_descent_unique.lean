module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.torsor_evaluation_nat_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp

public section

open CategoryTheory Opposite AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z v₁ u₁

section Labels

variable {S : Scheme.{u}} {G H : Grp (Over S)} (ρ : H ⟶ G)
  (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})

/-- Forget the group labels in the Grothendieck category of a restricted trivial action. -/
private noncomputable def forgetTrivialLabels :
    ((trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup
      (yonedaGrp.map ρ)).action.Grothendieck ⥤ Z.Grothendieck where
  obj x := ⟨x.base.base, x.fiber⟩
  map f := ⟨f.base.base, f.fiber⟩
  map_id x := (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) (trivialCoherentAction (yonedaGrp.obj G) Z).action ⋙
    grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z).map_id x
  map_comp f g := (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) (trivialCoherentAction (yonedaGrp.obj G) Z).action ⋙
    grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z).map_comp f g

private lemma forgetTrivialLabels_forget :
    forgetTrivialLabels ρ Z ⋙ Pseudofunctor.Grothendieck.forget Z =
      Pseudofunctor.Grothendieck.forget _ ⋙
        Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H)) := rfl

end Labels

set_option backward.isDefEq.respectTransparency false in
/-- Two morphisms that evaluate one restricted equivariant cocone are isomorphic: their total
functors are related by a natural isomorphism over the identity of the slice. Here `A` is a
coherent `G`-action (`coherent_group_presheaf_action`), `A.restrictGroup` is its restriction
to `H` along `ρ` (`coherent_action_restriction`), and the source is the `H`-torsor
presentation of the action quotient `[X/H]` (`stack_action_quotient`). -/
@[blueprint "torsor_quotient_cocone_descent_unique"]
theorem IsTorsorQuotientCoconeEvaluation.existsIso {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {ρ : H ⟶ G} {X Z : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d d' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val}
    (hd : IsTorsorQuotientCoconeEvaluation ρ X Z A c d)
    (hd' : IsTorsorQuotientCoconeEvaluation ρ X Z A c d') :
    ∃ e : Pseudofunctor.CoGrothendieck.map d ≅ Pseudofunctor.CoGrothendieck.map d',
      ∀ x, (Pseudofunctor.CoGrothendieck.forget Z.val).map (e.hom.app x) = 𝟙 x.base := by
  obtain ⟨χ, hb, ha, hm⟩ := hd
  obtain ⟨χ', hb', ha', hm'⟩ := hd'
  have hg (V : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨V⟩) := Z.property.1 V
  have : Z.val.IsStack (Scheme.fppfTopology.over S) := Z.property.2
  exact torsorEvaluation_exists_natIso
    (B := (trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup (yonedaGrp.map ρ))
    (forgetTrivialLabels ρ Z.val) (forgetTrivialLabels_forget ρ Z.val)
    ((stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor ⋙
      stackActionQuotientTotalMap H (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := A) (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c))
    (CategoryTheory.Functor.congr_obj (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).2.property)
    d d' χ χ' hb (fun t l => eq_of_heq ((hb' t l).trans (hb t l).symm)) ha ha' hm hm'

end HodgeAtoms.Stack
