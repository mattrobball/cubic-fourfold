module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection

import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.grothendieck_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.eq_of_comp_fiberInclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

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

/-- Postcomposition with two equivariant maps whose Grothendieck functors are isomorphic over
the labels gives isomorphic functors. -/
private noncomputable def postcompIso (α β : A.action ⟶ B.action)
    (ρ : Pseudofunctor.Grothendieck.map α ≅ Pseudofunctor.Grothendieck.map β)
    (hρ : ∀ x, (ρ.hom.app x).base = 𝟙 x.base) (Q : Mod (Over S) G.X) :
    coherentEquivariantMapsPostcomp G α Q ≅ coherentEquivariantMapsPostcomp G β Q := by
  have hρ' : ∀ x, (ρ.inv.app x).base = 𝟙 x.base := fun x => by
    have h : (ρ.hom.app x).base ≫ (ρ.inv.app x).base = 𝟙 x.base :=
      congrArg Pseudofunctor.Grothendieck.Hom.base (ρ.hom_inv_id_app x)
    rw [hρ x] at h
    exact (Category.id_comp _).symm.trans h
  refine NatIso.ofComponents (fun P =>
    { hom := ⟨Functor.whiskerLeft P.1 ρ.hom, ?_⟩
      inv := ⟨Functor.whiskerLeft P.1 ρ.inv, ?_⟩
      hom_inv_id := ?_
      inv_hom_id := ?_ }) ?_
  · have a2 := ((coherentEquivariantMapsPostcomp G α Q).obj P).2
    have b2 := ((coherentEquivariantMapsPostcomp G β Q).obj P).2
    refine IsHomLift.of_fac _ _ _ a2 b2 ?_
    apply NatTrans.ext
    funext d
    rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
    change 𝟙 _ = eqToHom _ ≫ (ρ.hom.app (P.1.obj d)).base ≫ eqToHom _
    rw [hρ]
    erw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  · have a2 := ((coherentEquivariantMapsPostcomp G α Q).obj P).2
    have b2 := ((coherentEquivariantMapsPostcomp G β Q).obj P).2
    refine IsHomLift.of_fac _ _ _ b2 a2 ?_
    apply NatTrans.ext
    funext d
    rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
    change 𝟙 _ = eqToHom _ ≫ (ρ.inv.app (P.1.obj d)).base ≫ eqToHom _
    rw [hρ']
    erw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  · apply Functor.Fiber.hom_ext
    apply NatTrans.ext
    funext d
    exact ρ.hom_inv_id_app _
  · apply Functor.Fiber.hom_ext
    apply NatTrans.ext
    funext d
    exact ρ.inv_hom_id_app _
  · intro P P' φ
    apply Functor.Fiber.hom_ext
    apply NatTrans.ext
    funext d
    exact ρ.hom.naturality (φ.1.app d)

/-- A morphism which the outer projection sends to an identity lies over an identity. -/
private theorem liesOver_of_forget {x y : StackActionQuotientTotal G D} (f : x ⟶ y)
    (h : ∃ e, (Pseudofunctor.CoGrothendieck.forget _).map f = eqToHom e) :
    ∃ e, (stackActionQuotientProjection G D).map f = eqToHom e := by
  obtain ⟨e, h⟩ := h
  refine ⟨congrArg (Pseudofunctor.CoGrothendieck.forget _).obj e, ?_⟩
  change (Pseudofunctor.CoGrothendieck.forget _).map
    ((Pseudofunctor.CoGrothendieck.forget _).map f) = _
  rw [h, eqToHom_map]
  rfl

/-- Postcomposition isomorphisms are compatible with precomposition of equivariant maps. -/
private theorem postcompIso_precomp (α β : A.action ⟶ B.action)
    (ρ : Pseudofunctor.Grothendieck.map α ≅ Pseudofunctor.Grothendieck.map β)
    (hρ : ∀ x, (ρ.hom.app x).base = 𝟙 x.base) {Q Q' : (Mod (Over S) G.X)ᵒᵖ} (t : Q ⟶ Q')
    (P : CoherentEquivariantMaps G A Q.unop) :
    ∃ h₁ h₂, (postcompIso G α β ρ hρ Q'.unop).hom.app
        (((coherentEquivariantMapsFunctor G A).map t).toFunctor.obj P) =
      eqToHom h₁ ≫ ((coherentEquivariantMapsFunctor G B).map t).toFunctor.map
        ((postcompIso G α β ρ hρ Q.unop).hom.app P) ≫ eqToHom h₂ := by
  refine ⟨rfl, rfl, ?_⟩
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine Eq.trans ?_ (Category.comp_id _).symm
  rfl

/-- Isomorphic equivariant maps induce isomorphic functors of total categories of the action
quotients, over the projections. -/
theorem stackActionQuotientTotalMap_congr_iso (α β : A.action ⟶ D.action) (e : α ≅ β) :
    ∃ θ : stackActionQuotientTotalMap G α ≅ stackActionQuotientTotalMap G β,
      ∀ x, ∃ h, (stackActionQuotientProjection G D).map (θ.hom.app x) = eqToHom h := by
  obtain ⟨ρ, hρ⟩ := grothendieck_map_iso e
  obtain ⟨θ, hθ⟩ := exists_coGrothendieck_mapNatTrans_iso
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G α))
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G β))
    (fun x => Cat.Hom.isoMk (postcompIso G α β ρ hρ _))
    (fun t P => postcompIso_precomp G α β ρ hρ ((torsorTotalSpace G).op.map t) P)
  exact ⟨θ, fun x => liesOver_of_forget G _ (hθ x)⟩

/-- Postcomposition with a composite is the composite of the postcompositions. -/
private theorem postcomp_comp (α : A.action ⟶ B.action) (β : B.action ⟶ D.action)
    (Q : Mod (Over S) G.X) :
    coherentEquivariantMapsPostcomp G (α ≫ β) Q =
      coherentEquivariantMapsPostcomp G α Q ⋙ coherentEquivariantMapsPostcomp G β Q := by
  apply eq_of_comp_fiberInclusion
  change Functor.Fiber.fiberInclusion ⋙ (Functor.whiskeringRight _ _ _).obj
      (Pseudofunctor.Grothendieck.map (α ≫ β)) =
    (Functor.Fiber.fiberInclusion ⋙ (Functor.whiskeringRight _ _ _).obj
      (Pseudofunctor.Grothendieck.map α)) ⋙ (Functor.whiskeringRight _ _ _).obj
      (Pseudofunctor.Grothendieck.map β)
  rw [Pseudofunctor.Grothendieck.map_comp_eq]
  rfl

/-- The equivariant postcomposition of a composite is the composite. -/
private theorem functorMap_comp (α : A.action ⟶ B.action) (β : B.action ⟶ D.action) :
    Functor.whiskerLeft (torsorTotalSpace G).op
        (coherentEquivariantMapsFunctorMap G (α ≫ β)) =
      Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G α) ≫
        Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G β) := by
  apply NatTrans.ext
  funext Q
  apply Cat.Hom.ext
  exact postcomp_comp G α β _

/-- The functor of total categories of a composite equivariant map is isomorphic to the
composite, over the projections. -/
theorem stackActionQuotientTotalMap_comp_iso (α : A.action ⟶ B.action) (β : B.action ⟶ D.action) :
    ∃ θ : stackActionQuotientTotalMap G α ⋙ stackActionQuotientTotalMap G β ≅
        stackActionQuotientTotalMap G (α ≫ β),
      ∀ x, ∃ h, (stackActionQuotientProjection G D).map (θ.hom.app x) = eqToHom h := by
  obtain ⟨θ, hθ⟩ := exists_coGrothendieck_mapNatTrans_comp_iso _ _ _ (functorMap_comp G α β)
  exact ⟨θ, fun x => liesOver_of_forget G _ (hθ x)⟩

private lemma id_toPseudofunctor'_isoMapOfCommSq_app
    {X₁ X₂ Y₁ Y₂ : LocallyDiscrete Cat.{u + 1, u + 1}}
    {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂} {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂}
    (sq : CommSq t l r b) (z : X₁.as) :
    (((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.isoMapOfCommSq sq).hom.toNatTrans.app z) =
      eqToHom (by
        have h : t.as ≫ r.as = l.as ≫ b.as := congrArg (fun k : X₁ ⟶ Y₂ => k.as) sq.w
        exact congrArg (fun (G : X₁.as ⟶ Y₂.as) => G.toFunctor.obj z) h) := by
  have h : t ≫ r = l ≫ b := sq.w
  unfold Pseudofunctor.isoMapOfCommSq Pseudofunctor.mapComp'
  have htr : ∀ {φ : X₁ ⟶ Y₂} (hφ : l ≫ b = φ),
      (eqToIso (congrArg (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.map hφ.symm)).hom.toNatTrans.app z =
        eqToHom (by subst hφ; rfl) := by
    rintro φ rfl; rfl
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, htr h.symm]
  erw [Category.id_comp, Category.comp_id]
  rfl

private lemma coGrothendieck_map_mapNatTrans_comp {C : Type*} [Category C]
    {F₁ F₂ F₃ : Cᵒᵖ ⥤ Cat.{u + 1, u + 1}} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) :
    Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans α) ⋙
      Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans β) =
    Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans (α ≫ β)) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun x y f => ?_)
  apply heq_of_eq
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  · dsimp only [Functor.comp_map, Pseudofunctor.CoGrothendieck.map, Pseudofunctor.mapNatTrans]
    simp only [Functor.map_comp, Category.assoc]
    erw [id_toPseudofunctor'_isoMapOfCommSq_app, id_toPseudofunctor'_isoMapOfCommSq_app,
      id_toPseudofunctor'_isoMapOfCommSq_app]
    erw [eqToHom_map, eqToHom_trans, Category.assoc, eqToHom_trans]
    rfl
  · rfl

/-- `stackActionQuotientTotalMap` is functorial under composition of equivariant maps. -/
theorem stackActionQuotientTotalMap_comp
    {F₁ F₂ F₃ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂}
    {C : CoherentGroupPresheafAction (yonedaGrp.obj G) F₃}
    (j : A.action ⟶ B.action) (i : B.action ⟶ C.action) :
    stackActionQuotientTotalMap G j ⋙ stackActionQuotientTotalMap G i =
      stackActionQuotientTotalMap G (j ≫ i) := by
  unfold stackActionQuotientTotalMap
  rw [coGrothendieck_map_mapNatTrans_comp, ← Functor.whiskerLeft_comp,
    coherentEquivariantMapsFunctorMap_comp]

/-- The forgetful functor from the total category of the action quotient to the total category
of `BG`. -/
noncomputable abbrev actionQuotientForgetBG {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    StackActionQuotientTotal G A ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck :=
  Pseudofunctor.CoGrothendieck.forget
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
      (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')

/-- Isomorphic equivariant maps induce isomorphic functors of total categories of the action
quotients, over the forgetful maps to the total category of `BG`. -/
theorem stackActionQuotientTotalMap_congr_iso_U (α β : A.action ⟶ D.action) (e : α ≅ β) :
    ∃ θ : Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans
          (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G α))) ≅
        Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans
          (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G β))),
      ∀ x, ∃ h, (actionQuotientForgetBG G D).map (θ.hom.app x) = eqToHom h := by
  obtain ⟨ρ, hρ⟩ := grothendieck_map_iso e
  exact exists_coGrothendieck_mapNatTrans_iso
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G α))
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G β))
    (fun x => Cat.Hom.isoMk (postcompIso G α β ρ hρ _))
    (fun t P => postcompIso_precomp G α β ρ hρ ((torsorTotalSpace G).op.map t) P)

/-- The composite of the canonical comparison isomorphisms for `α, β` and a given isomorphism
`α ≫ β ≅ δ` lies over the identity on the forgetful maps to the total category of `BG`. -/
theorem stackActionQuotientTotalMap_comp_iso_U (α : A.action ⟶ B.action) (β : B.action ⟶ D.action)
    (δ : A.action ⟶ D.action) (cell : α ≫ β ≅ δ) :
    ∃ t : (Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans
            (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G α)))) ⋙
          (Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans
            (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G β)))) ≅
        (Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans
            (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G δ)))),
      ∀ x, (actionQuotientForgetBG G D).map (t.hom.app x) =
        𝟙 ((actionQuotientForgetBG G A).obj x) := by
  obtain ⟨θ1, h1⟩ := exists_coGrothendieck_mapNatTrans_comp_iso _ _ _ (functorMap_comp G α β)
  obtain ⟨θ2, h2⟩ := stackActionQuotientTotalMap_congr_iso_U G (α ≫ β) δ cell
  refine ⟨θ1 ≪≫ θ2, fun x => ?_⟩
  obtain ⟨k1, e1⟩ := h1 x
  obtain ⟨k2, e2⟩ := h2 x
  have h12 : (θ1 ≪≫ θ2).hom.app x = θ1.hom.app x ≫ θ2.hom.app x := by
    simp only [Iso.trans_hom, NatTrans.comp_app]
  rw [h12, Functor.map_comp, e1, e2, eqToHom_trans k1 k2]
  have hsub : k1.trans k2 = rfl := Subsingleton.elim _ _
  rw [hsub]
  rfl

end HodgeAtoms.Stack
