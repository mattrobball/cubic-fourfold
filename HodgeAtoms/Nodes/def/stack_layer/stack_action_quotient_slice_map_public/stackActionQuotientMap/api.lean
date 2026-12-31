module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap

import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap_comp_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
  {D : CoherentGroupPresheafAction (yonedaGrp.obj G) K}

/-- Fibred functors which compose up to isomorphism after fully faithful presentations compose
up to an isomorphism over identities. -/
private theorem exists_iso_comp_over {C₁ C₂ C₃ T₁ T₂ T₃ E : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Category* T₁] [Category* T₂] [Category* T₃] [Category* E]
    (sα : C₁ ⥤ C₂) (sβ : C₂ ⥤ C₃) (sδ : C₁ ⥤ C₃) (P : C₁ ⥤ T₁) (Q : C₂ ⥤ T₂) (R : C₃ ⥤ T₃)
    [R.Full] [R.Faithful] (tα : T₁ ⥤ T₂) (tβ : T₂ ⥤ T₃) (tδ : T₁ ⥤ T₃)
    (eα : sα ⋙ Q ≅ P ⋙ tα) (eβ : sβ ⋙ R ≅ Q ⋙ tβ) (eδ : sδ ⋙ R ≅ P ⋙ tδ)
    (θ : tα ⋙ tβ ≅ tδ) (p₂ : T₂ ⥤ E) (p₃ : T₃ ⥤ E) (q : C₃ ⥤ E) (hq : R ⋙ p₃ = q)
    (hβ : tβ ⋙ p₃ = p₂) (a : ∀ x, ∃ h, p₂.map (eα.hom.app x) = eqToHom h)
    (b : ∀ x, ∃ h, p₃.map (eβ.hom.app x) = eqToHom h)
    (c : ∀ x, ∃ h, p₃.map (θ.hom.app x) = eqToHom h)
    (d : ∀ x, ∃ h, p₃.map (eδ.hom.app x) = eqToHom h) :
    ∃ ee : sα ⋙ sβ ≅ sδ, ∀ x, ∃ h, q.map (ee.hom.app x) = eqToHom h := by
  have comp : ∀ {x y z : T₃} {f : x ⟶ y} {g : y ⟶ z}, (∃ h, p₃.map f = eqToHom h) →
      (∃ h, p₃.map g = eqToHom h) → ∃ h, p₃.map (f ≫ g) = eqToHom h := by
    rintro x y z f g ⟨h1, e1⟩ ⟨h2, e2⟩
    exact ⟨h1.trans h2, by rw [Functor.map_comp, e1, e2, eqToHom_trans]⟩
  let N : (sα ⋙ sβ) ⋙ R ≅ sδ ⋙ R :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft sα eβ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eα tβ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P θ ≪≫ eδ.symm
  refine ⟨Functor.fullyFaithfulCancelRight R N, fun x => ?_⟩
  have h2 : ∃ h, p₃.map (tβ.map (eα.hom.app x)) = eqToHom h := by
    obtain ⟨h, e⟩ := a x
    have e' := Functor.congr_hom hβ (eα.hom.app x)
    rw [Functor.comp_map, e, eqToHom_trans, eqToHom_trans] at e'
    exact ⟨_, e'⟩
  have h4 : ∃ h, p₃.map (eδ.inv.app x) = eqToHom h := by
    obtain ⟨h, e⟩ := d x
    refine ⟨h.symm, ?_⟩
    rw [← cancel_epi (p₃.map (eδ.hom.app x)), ← Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, e, eqToHom_trans, eqToHom_refl]
  have hN : N.hom.app x = ((eβ.hom.app (sα.obj x) ≫ tβ.map (eα.hom.app x)) ≫
      θ.hom.app (P.obj x)) ≫ eδ.inv.app x := by
    simp [N]
  have hmap : R.map ((Functor.fullyFaithfulCancelRight R N).hom.app x) = N.hom.app x := by
    simp
  have h : ∃ h, (R ⋙ p₃).map ((Functor.fullyFaithfulCancelRight R N).hom.app x) =
      eqToHom h := by
    change ∃ h, p₃.map (R.map _) = eqToHom h
    rw [hmap, hN]
    exact comp (comp (comp (b _) h2) (c _)) h4
  obtain ⟨h, e⟩ := h
  have e' := Functor.congr_hom hq.symm ((Functor.fullyFaithfulCancelRight R N).hom.app x)
  rw [e, eqToHom_trans, eqToHom_trans] at e'
  exact ⟨_, e'⟩

/-- The quotient maps compose when the total categories do, over the projections. -/
private theorem quotientMap_comp_iso [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (X Y Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (α : A.action ⟶ B.action) (β : B.action ⟶ D.action) (δ : A.action ⟶ D.action)
    (θ : stackActionQuotientTotalMap G α ⋙ stackActionQuotientTotalMap G β ≅
      stackActionQuotientTotalMap G δ)
    (hθ : ∀ x, ∃ h, (stackActionQuotientProjection G D).map (θ.hom.app x) = eqToHom h) :
    Nonempty (@Iso
      ((stackActionQuotient G X A).X.toSchPseudofunctor ⟶
        (stackActionQuotient G Z D).X.toSchPseudofunctor) _
      (((stackActionQuotientMap G X Y A B α).left :
          (stackActionQuotient G X A).X.toSchPseudofunctor ⟶
            (stackActionQuotient G Y B).X.toSchPseudofunctor) ≫
        ((stackActionQuotientMap G Y Z B D β).left :
          (stackActionQuotient G Y B).X.toSchPseudofunctor ⟶
            (stackActionQuotient G Z D).X.toSchPseudofunctor))
      ((stackActionQuotientMap G X Z A D δ).left)) := by
  obtain ⟨eα, hα⟩ := stackActionQuotientSliceMap_comparison G X Y A B α
  obtain ⟨eβ, hβ⟩ := stackActionQuotientSliceMap_comparison G Y Z B D β
  obtain ⟨eδ, hδ⟩ := stackActionQuotientSliceMap_comparison G X Z A D δ
  obtain ⟨ee, hee⟩ := exists_iso_comp_over _ _ _ _ _ _ _ _ _ eα eβ eδ θ
    (stackActionQuotientProjection G B) (stackActionQuotientProjection G D)
    (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSlicePresentation G Z D).1)
    (stackActionQuotientSlicePresentation G Z D).2.property
    (stackActionQuotientTotalMap_comp_projection G β) hα hβ hθ hδ
  refine ⟨StackOver.ofSliceMapComp _ _ _ _ _ _
    (stackActionQuotientSliceMap G X Y A B α) (stackActionQuotientSliceMap G Y Z B D β)
    (stackActionQuotientSliceMap G X Z A D δ) ee (fun x => ?_)⟩
  obtain ⟨h, e⟩ := hee x
  exact e

/-- The quotient map of a composite equivariant map is isomorphic to the composite of the
quotient maps. -/
theorem stackActionQuotientMap_comp [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (X Y Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (α : A.action ⟶ B.action) (β : B.action ⟶ D.action) :
    Nonempty (@Iso
      ((stackActionQuotient G X A).X.toSchPseudofunctor ⟶
        (stackActionQuotient G Z D).X.toSchPseudofunctor) _
      (((stackActionQuotientMap G X Y A B α).left :
          (stackActionQuotient G X A).X.toSchPseudofunctor ⟶
            (stackActionQuotient G Y B).X.toSchPseudofunctor) ≫
        ((stackActionQuotientMap G Y Z B D β).left :
          (stackActionQuotient G Y B).X.toSchPseudofunctor ⟶
            (stackActionQuotient G Z D).X.toSchPseudofunctor))
      ((stackActionQuotientMap G X Z A D (α ≫ β)).left)) := by
  obtain ⟨θ, hθ⟩ := stackActionQuotientTotalMap_comp_iso G α β
  exact quotientMap_comp_iso G X Y Z A B D α β (α ≫ β) θ hθ

/-- Isomorphic equivariant maps induce isomorphic maps of action quotients. -/
theorem stackActionQuotientMap_congr [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (α α' : A.action ⟶ B.action) (e : α ≅ α') :
    Nonempty (@Iso
      ((stackActionQuotient G X A).X.toSchPseudofunctor ⟶
        (stackActionQuotient G Y B).X.toSchPseudofunctor) _
      ((stackActionQuotientMap G X Y A B α).left)
      ((stackActionQuotientMap G X Y A B α').left)) := by
  obtain ⟨θ, hθ⟩ := stackActionQuotientTotalMap_comp_iso G α (𝟙 B.action)
  obtain ⟨θ₁, hθ₁⟩ := stackActionQuotientTotalMap_congr_iso G (α ≫ 𝟙 B.action) α (Bicategory.rightUnitor α)
  obtain ⟨θ₂, hθ₂⟩ := stackActionQuotientTotalMap_congr_iso G (α ≫ 𝟙 B.action) α'
    (Bicategory.rightUnitor α ≪≫ e)
  have comp : ∀ {x y z : StackActionQuotientTotal G B} {f : x ⟶ y} {g : y ⟶ z},
      (∃ h, (stackActionQuotientProjection G B).map f = eqToHom h) →
      (∃ h, (stackActionQuotientProjection G B).map g = eqToHom h) →
      ∃ h, (stackActionQuotientProjection G B).map (f ≫ g) = eqToHom h := by
    rintro x y z f g ⟨h1, e1⟩ ⟨h2, e2⟩
    exact ⟨h1.trans h2, by rw [Functor.map_comp, e1, e2, eqToHom_trans]⟩
  obtain ⟨i⟩ := quotientMap_comp_iso G X Y Y A B B α (𝟙 _) α (θ ≪≫ θ₁)
    (fun x => comp (hθ x) (hθ₁ x))
  obtain ⟨i'⟩ := quotientMap_comp_iso G X Y Y A B B α (𝟙 _) α' (θ ≪≫ θ₂)
    (fun x => comp (hθ x) (hθ₂ x))
  exact ⟨i.symm ≪≫ i'⟩

end HodgeAtoms.Stack
