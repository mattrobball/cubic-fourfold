module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap

import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.eq_of_comp_fiberInclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

/-! # The map of action quotients induced by the identity -/

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u v v₂ u₂

namespace HodgeAtoms.Stack

/-- The functor of total categories given by the identity transformation of a category-valued
functor is isomorphic to the identity, over the base. -/
theorem exists_coGrothendieck_mapNatTrans_id_iso {C : Type u} [Category.{v} C]
    (f : Cᵒᵖ ⥤ Cat.{v₂, u₂}) :
    ∃ θ : Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{v₂, u₂}).toPseudofunctor'.mapNatTrans (𝟙 f)) ≅
        𝟭 _, ∀ x, ∃ h, (Pseudofunctor.CoGrothendieck.forget _).map (θ.hom.app x) = eqToHom h := by
  let I := (𝟭 Cat.{v₂, u₂}).toPseudofunctor'
  let σ := I.mapNatTransId f
  let θ₁ : Pseudofunctor.CoGrothendieck.map (I.mapNatTrans (𝟙 f)) ≅
      Pseudofunctor.CoGrothendieck.map (𝟙 (f.toPseudofunctor.comp I)) :=
    NatIso.ofComponents (fun x => totalModificationComponent σ x)
      (fun k => totalModificationComponent_naturality σ k)
  have h₁ : ∀ x, (Pseudofunctor.CoGrothendieck.forget _).map (θ₁.hom.app x) = 𝟙 _ := by
    intro x
    change (Pseudofunctor.CoGrothendieck.forget _).map (totalModificationComponent σ x).hom = 𝟙 _
    rw [totalModificationComponent_hom]
    rfl
  refine ⟨θ₁ ≪≫ eqToIso (Pseudofunctor.CoGrothendieck.map_id_eq _), fun x => ⟨rfl, ?_⟩⟩
  refine (Functor.map_comp _ _ _).trans ((congrArg (· ≫ _) (h₁ x)).trans
    ((Category.id_comp _).trans ?_))
  rw [eqToIso.hom, eqToHom_app, eqToHom_map]
  rfl

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- Postcomposition with the identity on the total category of an action quotient is isomorphic
to the identity, over the projection. -/
theorem exists_stackActionQuotientTotalMap_id_iso
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    ∃ θ : stackActionQuotientTotalMap G (𝟙 A.action) ≅ 𝟭 (StackActionQuotientTotal G A),
      ∀ x, ∃ h, (stackActionQuotientProjection G A).map (θ.hom.app x) = eqToHom h := by
  have h : Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G (𝟙 A.action)) =
      𝟙 _ := by
    apply NatTrans.ext
    funext Q
    apply Cat.Hom.ext
    change coherentEquivariantMapsPostcomp G (𝟙 A.action) _ = 𝟭 _
    apply eq_of_comp_fiberInclusion
    change Functor.Fiber.fiberInclusion ⋙ (Functor.whiskeringRight _ _ _).obj
      (Pseudofunctor.Grothendieck.map (𝟙 A.action)) = _
    rw [Pseudofunctor.Grothendieck.map_id_eq]
    rfl
  obtain ⟨θ, hθ⟩ := exists_coGrothendieck_mapNatTrans_id_iso
    ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
  have h' : stackActionQuotientTotalMap G (𝟙 A.action) =
      Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans (𝟙 _)) :=
    congrArg (fun t => Pseudofunctor.CoGrothendieck.map
      ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans t)) h
  rw [h']
  refine ⟨θ, fun x => ?_⟩
  obtain ⟨e, h⟩ := hθ x
  refine ⟨congrArg (Pseudofunctor.CoGrothendieck.forget _).obj e, ?_⟩
  change (Pseudofunctor.CoGrothendieck.forget _).map
    ((Pseudofunctor.CoGrothendieck.forget _).map (θ.hom.app x)) = _
  rw [h, eqToHom_map]
  rfl

/-- An endofunctor over a base which becomes the identity after a fully faithful functor over the
base is isomorphic to the identity over the base. -/
theorem exists_iso_id_of_comp_iso {C T E : Type*} [Category* C] [Category* T] [Category* E]
    (s : C ⥤ C) (R : C ⥤ T) [R.Full] [R.Faithful] (t : T ⥤ T) (p : T ⥤ E) (q : C ⥤ E)
    (hq : R ⋙ p = q) (e : s ⋙ R ≅ R ⋙ t) (θ : t ≅ 𝟭 T)
    (he : ∀ x, ∃ h, p.map (e.hom.app x) = eqToHom h)
    (hθ : ∀ x, ∃ h, p.map (θ.hom.app x) = eqToHom h) :
    ∃ i : s ≅ 𝟭 C, ∀ x, ∃ h, q.map (i.hom.app x) = eqToHom h := by
  subst hq
  let N : s ⋙ R ≅ 𝟭 C ⋙ R := e ≪≫ Functor.isoWhiskerLeft R θ
  refine ⟨Functor.fullyFaithfulCancelRight R N, fun x => ?_⟩
  have hmap : R.map ((Functor.fullyFaithfulCancelRight R N).hom.app x) = N.hom.app x := by simp
  obtain ⟨h₁, e₁⟩ := he x
  obtain ⟨h₂, e₂⟩ := hθ (R.obj x)
  refine ⟨h₁.trans h₂, ?_⟩
  change p.map (R.map _) = _
  rw [hmap]
  change p.map (e.hom.app x ≫ θ.hom.app (R.obj x)) = _
  rw [Functor.map_comp, e₁, e₂, eqToHom_trans]

/-- The map of action quotients induced by the identity is isomorphic to the identity. -/
theorem stackActionQuotientMap_id_iso [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    Nonempty (@Iso
      ((stackActionQuotient G X A).X.toSchPseudofunctor ⟶
        (stackActionQuotient G X A).X.toSchPseudofunctor) _
      ((stackActionQuotientMap G X X A A (𝟙 A.action)).left)
      (𝟙 _)) := by
  obtain ⟨θ, hθ⟩ := exists_stackActionQuotientTotalMap_id_iso G A
  obtain ⟨e, he⟩ := stackActionQuotientSliceMap_comparison G X X A A (𝟙 A.action)
  obtain ⟨i, hi⟩ := exists_iso_id_of_comp_iso _
    (stackActionQuotientSlicePresentation G X A).2.val.functor _
    (stackActionQuotientProjection G A)
    (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSlicePresentation G X A).1)
    (stackActionQuotientSlicePresentation G X A).2.property e θ he hθ
  have hP := stackActionQuotient_isStack G X A (stackActionQuotientSlicePresentation G X A).1
    (stackActionQuotientSlicePresentation G X A).2.val
    (stackActionQuotientSlicePresentation G X A).2.property
  obtain ⟨j⟩ := StackOver.ofSliceMap_congr hP.1 hP.1 hP.2 hP.2
    (stackActionQuotientSliceMap G X X A A (𝟙 A.action)) (Pseudofunctor.StrongTrans.id _)
    (i ≪≫ eqToIso (Pseudofunctor.CoGrothendieck.map_id_eq _).symm) (fun x => by
      obtain ⟨h, e⟩ := hi x
      refine (Functor.map_comp _ _ _).trans ?_
      rw [e, eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]
      rfl)
  obtain ⟨j'⟩ := StackOver.ofSliceMap_id_iso hP.1 hP.2
  exact ⟨j ≪≫ j'⟩

end HodgeAtoms.Stack
