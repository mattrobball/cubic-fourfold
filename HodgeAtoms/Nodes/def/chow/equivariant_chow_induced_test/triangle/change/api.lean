module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.intertwine

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Change of group commutes with a quotient map whenever the two chosen
unit cocones intertwine with the original equivariant map. -/
theorem changeGroupMap_intertwine {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (t : A.action ⟶ B.action)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
    (d : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G Y B).val).action)
    (h : Nonempty (t ≫ d ≅ c ≫ (CategoryTheory.Grothendieck.forget
      (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft
        (stackActionQuotientSliceMap G X Y A B t))) :
    let a := A.restrictGroup (yonedaGrp.map ρ)
    let b := B.restrictGroup (yonedaGrp.map ρ)
    let r := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := B) t
    Nonempty (((stackActionQuotientChangeGroupMap G ρ X A c).left ≫
        (stackActionQuotientMap G X Y A B t).left :
        (stackActionQuotient H X a).X.toSchPseudofunctor ⟶
        (stackActionQuotient G Y B).X.toSchPseudofunctor) ≅
      (stackActionQuotientMap H X Y a b r).left ≫ (stackActionQuotientChangeGroupMap G ρ Y B d).left) := by
  intro a b r
  let Z := stackActionQuotientSliceStack G X A
  let W := stackActionQuotientSliceStack G Y B
  let p := torsorQuotientCoconeDescentMap ρ X Z A c
  let q := torsorQuotientCoconeDescentMap ρ Y W B d
  let e := stackActionQuotientSliceMap G X Y A B t
  let l := stackActionQuotientSliceMap H X Y a b r
  obtain ⟨ε, hε⟩ := (stackActionQuotientChangeGroupMap_isEvaluation G ρ X A c).intertwine_map
    (stackActionQuotientChangeGroupMap_isEvaluation G ρ Y B d) t e h
  refine ⟨StackOver.ofSliceMapComp _ _ _ _ _ _ p e (p ≫ e)
    (Pseudofunctor.CoGrothendieck.mapCompIso p e).symm (fun _ => rfl) ≪≫
    (StackOver.ofSliceMapComp _ _ _ _ _ _ l q (p ≫ e)
      ((Pseudofunctor.CoGrothendieck.mapCompIso l q).symm ≪≫ ε) ?_).symm⟩
  intro x
  change (Pseudofunctor.CoGrothendieck.forget W.val).map (𝟙 _ ≫ ε.hom.app x) = _
  rw [Category.id_comp]
  exact hε x

end HodgeAtoms.Stack
