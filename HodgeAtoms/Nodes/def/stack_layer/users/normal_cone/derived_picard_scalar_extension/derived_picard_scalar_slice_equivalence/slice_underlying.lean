module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_pushforward_functor_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws

/-!
# Two routes to the quotient diagram of a slice

A morphism over a slice presented by a slice transport and pushforwards agrees with the morphism
obtained by first pushing forward over the site and then restricting.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The pushforward along a composite is isomorphic to the composite of the pushforwards. -/
theorem IsAdditiveQuotientPushforward.isIsomorphic_comp
    {d e k : Arrow (Sheaf J AddCommGrpCat.{w})} {f : d ⟶ e} {f' : e ⟶ k} {f'' : d ⟶ k}
    (h : f'' = f ≫ f')
    {g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)}
    {g' : (PicardStackDiagram.ofArrow J e).Hom (PicardStackDiagram.ofArrow J k)
      (quotientPicardRestriction J e) (quotientPicardRestriction J k)}
    {g'' : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J k)
      (quotientPicardRestriction J d) (quotientPicardRestriction J k)}
    (hg : IsAdditiveQuotientPushforward J f g) (hg' : IsAdditiveQuotientPushforward J f' g')
    (hg'' : IsAdditiveQuotientPushforward J f'' g'') : g''.IsIsomorphic (g.comp g') := by
  subst h
  rw [additiveQuotientPushforward_unique J hg (additiveQuotientPushforward_spec J f),
    additiveQuotientPushforward_unique J hg' (additiveQuotientPushforward_spec J f'),
    additiveQuotientPushforward_unique J hg'' (additiveQuotientPushforward_spec J (f ≫ f'))]
  exact (quotientPicardPushforward_functorLaws J (additiveQuotientPushforward J)
    (additiveQuotientPushforward_spec J)).2 f f'

variable {U : C} [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

/-- A functor sends the components of an inverse and of the isomorphism to mutually inverse
morphisms. -/
theorem map_inv_app_comp_map_hom_app {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (G : B ⥤ E) {F F' : A ⥤ B} (j : F ≅ F') (X : A) :
    G.map (j.inv.app X) ≫ G.map (j.hom.app X) = 𝟙 (G.obj (F'.obj X)) := by
  rw [← G.map_comp, j.inv_hom_id_app, G.map_id]

/-- Pushing forward over the site, restricting to a slice and pushing forward along two maps
agrees with restricting and pushing forward along two maps with the same composite. -/
@[blueprint "slice_quotient_pushforward_routes"]
theorem slice_quotient_routes_isIsomorphic {d d' : Arrow (Sheaf J AddCommGrpCat.{w})} (s : d ⟶ d')
    {dU e' f' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    {t : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d ⟶ dU} {sU : dU ⟶ f'}
    {τ : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d' ⟶ e'} {χ : e' ⟶ f'}
    (h : t ≫ sU = (J.overPullback AddCommGrpCat.{w} U).mapArrow.map s ≫ τ ≫ χ)
    {g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J d')
      (quotientPicardRestriction J d) (quotientPicardRestriction J d')}
    (hg : IsAdditiveQuotientPushforward J s g)
    {gt : (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).Hom
      (PicardStackDiagram.ofArrow (J.over U) dU) (quotientPicardRestriction (J.over U) _)
      (quotientPicardRestriction (J.over U) dU)}
    (hgt : IsAdditiveQuotientPushforward (J.over U) t gt)
    {gU : (PicardStackDiagram.ofArrow (J.over U) dU).Hom (PicardStackDiagram.ofArrow (J.over U) f')
      (quotientPicardRestriction (J.over U) dU) (quotientPicardRestriction (J.over U) f')}
    (hgU : IsAdditiveQuotientPushforward (J.over U) sU gU)
    {gτ : (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d')).Hom
      (PicardStackDiagram.ofArrow (J.over U) e') (quotientPicardRestriction (J.over U) _)
      (quotientPicardRestriction (J.over U) e')}
    (hgτ : IsAdditiveQuotientPushforward (J.over U) τ gτ)
    {gχ : (PicardStackDiagram.ofArrow (J.over U) e').Hom (PicardStackDiagram.ofArrow (J.over U) f')
      (quotientPicardRestriction (J.over U) e') (quotientPicardRestriction (J.over U) f')}
    (hgχ : IsAdditiveQuotientPushforward (J.over U) χ gχ)
    {ηd : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U) _)}
    (hηd : quotientPicardSliceTensorLaw J U d ηd)
    {ηd' : ((PicardStackDiagram.ofArrow J d').reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d'))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d'))
      (quotientPicardRestriction (J.over U) _)}
    (hηd' : quotientPicardSliceTensorLaw J U d' ηd') :
    ((ηd.comp gt).comp gU).IsIsomorphic
      (((g.reindex (Over.forget U).op).comp (ηd'.comp gτ)).comp gχ) := by
  have h₀ := additiveQuotientPushforward_spec (J.over U)
    ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map s)
  have h₁ := additiveQuotientPushforward_spec (J.over U) (τ ≫ χ)
  have h₂ := additiveQuotientPushforward_spec (J.over U)
    ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map s ≫ τ ≫ χ)
  have e₁ := hgt.isIsomorphic_comp h.symm hgU h₂
  have e₂ := h₀.isIsomorphic_comp rfl h₁ h₂
  have e₃ := hgτ.isIsomorphic_comp rfl hgχ h₁
  have e₄ := quotientPicardSliceTensorLaw_pushforward J U s g _ hg h₀ ηd hηd ηd' hηd'
  refine (PicardStackMorphism.comp_assoc_isIsomorphic ηd gt gU).trans ?_
  refine ((PicardStackMorphism.IsIsomorphic.refl ηd).comp (e₁.symm.trans e₂)).trans ?_
  refine (PicardStackMorphism.comp_assoc_isIsomorphic ηd _ _).symm.trans ?_
  refine (e₄.symm.comp e₃).trans ?_
  refine (PicardStackMorphism.comp_assoc_isIsomorphic _ gτ gχ).symm.trans ?_
  exact (PicardStackMorphism.comp_assoc_isIsomorphic _ ηd' gτ).comp
    (PicardStackMorphism.IsIsomorphic.refl gχ)

/-- A comparison over a slice agrees with the restricted comparison over the site: both are
presented by a common morphism followed by the two routes to the quotient diagram of the slice. -/
@[blueprint "slice_underlying_comparison"]
theorem slice_underlying_isIsomorphic {d d' : Arrow (Sheaf J AddCommGrpCat.{w})} (s : d ⟶ d')
    {dU e' f' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    {t : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d ⟶ dU} {sU : dU ⟶ f'}
    {τ : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d' ⟶ e'} {χ : e' ⟶ f'}
    (h : t ≫ sU = (J.overPullback AddCommGrpCat.{w} U).mapArrow.map s ≫ τ ≫ χ)
    {g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J d')
      (quotientPicardRestriction J d) (quotientPicardRestriction J d')}
    (hg : IsAdditiveQuotientPushforward J s g)
    {gt : (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).Hom
      (PicardStackDiagram.ofArrow (J.over U) dU) (quotientPicardRestriction (J.over U) _)
      (quotientPicardRestriction (J.over U) dU)}
    (hgt : IsAdditiveQuotientPushforward (J.over U) t gt)
    {gU : (PicardStackDiagram.ofArrow (J.over U) dU).Hom (PicardStackDiagram.ofArrow (J.over U) f')
      (quotientPicardRestriction (J.over U) dU) (quotientPicardRestriction (J.over U) f')}
    (hgU : IsAdditiveQuotientPushforward (J.over U) sU gU)
    {gτ : (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d')).Hom
      (PicardStackDiagram.ofArrow (J.over U) e') (quotientPicardRestriction (J.over U) _)
      (quotientPicardRestriction (J.over U) e')}
    (hgτ : IsAdditiveQuotientPushforward (J.over U) τ gτ)
    {gχ : (PicardStackDiagram.ofArrow (J.over U) e').Hom (PicardStackDiagram.ofArrow (J.over U) f')
      (quotientPicardRestriction (J.over U) e') (quotientPicardRestriction (J.over U) f')}
    (hgχ : IsAdditiveQuotientPushforward (J.over U) χ gχ)
    {ηd : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U) _)}
    (hηd : quotientPicardSliceTensorLaw J U d ηd)
    {ηd' : ((PicardStackDiagram.ofArrow J d').reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d'))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d'))
      (quotientPicardRestriction (J.over U) _)}
    (hηd' : quotientPicardSliceTensorLaw J U d' ηd')
    {q : ((PicardStackDiagram.ofArrow J d').reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) e')
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d'))
      (quotientPicardRestriction (J.over U) e')}
    (hq : q = ηd'.comp gτ)
    {P : PicardStackDiagram Cᵒᵖ} {hP : P.Transition} {P' : PicardStackDiagram (Over U)ᵒᵖ}
    {hP' : P'.Transition}
    {η : P.Hom (PicardStackDiagram.ofArrow J d) hP (quotientPicardRestriction J d)}
    {c : P.Hom (PicardStackDiagram.ofArrow J d') hP (quotientPicardRestriction J d')}
    (hc : c.IsIsomorphic (η.comp g))
    {ηU : P'.Hom (PicardStackDiagram.ofArrow (J.over U) dU) hP' (quotientPicardRestriction _ dU)}
    {cU : P'.Hom (PicardStackDiagram.ofArrow (J.over U) f') hP' (quotientPicardRestriction _ f')}
    (hcU : cU.IsIsomorphic (ηU.comp gU))
    {R : PicardStackDiagram (Over U)ᵒᵖ} {hR : R.Transition}
    {κ : R.Hom (P.reindex (Over.forget U).op) hR
      (PicardStackDiagram.reindexTransition (Over.forget U).op hP)}
    {a : R.Hom P' hR hP'}
    (ha : (a.comp ηU).IsIsomorphic
      ((κ.comp ((η.reindex (Over.forget U).op).comp ηd)).comp gt)) :
    (a.comp cU).IsIsomorphic
      (κ.comp (((c.reindex (Over.forget U).op).comp q).comp gχ)) := by
  subst hq
  have e₁ := slice_quotient_routes_isIsomorphic s h hg hgt hgU hgτ hgχ hηd hηd'
  refine ((PicardStackMorphism.IsIsomorphic.refl a).comp hcU).trans ?_
  refine (PicardStackMorphism.comp_assoc_isIsomorphic a ηU gU).symm.trans ?_
  refine (ha.comp (PicardStackMorphism.IsIsomorphic.refl gU)).trans ?_
  refine ((PicardStackMorphism.comp_assoc_isIsomorphic κ _ gt).comp
    (PicardStackMorphism.IsIsomorphic.refl gU)).trans ?_
  refine (PicardStackMorphism.comp_assoc_isIsomorphic κ _ gU).trans ?_
  refine (PicardStackMorphism.IsIsomorphic.refl κ).comp ?_
  refine ((PicardStackMorphism.comp_assoc_isIsomorphic _ ηd gt).comp
    (PicardStackMorphism.IsIsomorphic.refl gU)).trans ?_
  refine (PicardStackMorphism.comp_assoc_isIsomorphic _ (ηd.comp gt) gU).trans ?_
  refine ((PicardStackMorphism.IsIsomorphic.refl _).comp e₁).trans ?_
  refine (PicardStackMorphism.comp_assoc_isIsomorphic _ _ gχ).symm.trans ?_
  refine PicardStackMorphism.IsIsomorphic.comp ?_ (PicardStackMorphism.IsIsomorphic.refl gχ)
  refine (PicardStackMorphism.comp_assoc_isIsomorphic _ _ _).symm.trans ?_
  refine PicardStackMorphism.IsIsomorphic.comp ?_ (PicardStackMorphism.IsIsomorphic.refl _)
  exact (PicardStackMorphism.reindex_comp_isIsomorphic (Over.forget U).op η g).symm.trans
    (hc.symm.reindex (Over.forget U).op)

/-- The comparison over a slice agrees with the restricted comparison over the site also when the
comparisons are written over equal, differently presented arrows of sheaves. -/
@[blueprint "slice_underlying_comparison_heq"]
theorem slice_underlying_isIsomorphic_of_heq
    -- the comparison of the two module truncations over the slice
    {d₀ : Arrow (Sheaf J AddCommGrpCat.{w})} {dU₀ : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    {gt : (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d₀)).Hom (PicardStackDiagram.ofArrow (J.over U) dU₀)
      (quotientPicardRestriction (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d₀)) (quotientPicardRestriction (J.over U) dU₀)}
    {t : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d₀ ⟶ dU₀} (hgt : IsAdditiveQuotientPushforward (J.over U) t gt)
    -- the slice transport of the sheaf truncation
    {d' d₁ : Arrow (Sheaf J AddCommGrpCat.{w})} {e' f₁ dU₁ : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    {gτ : (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d')).Hom (PicardStackDiagram.ofArrow (J.over U) e')
      (quotientPicardRestriction (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d')) (quotientPicardRestriction (J.over U) e')}
    {i : d' ⟶ d₁} {t₁ : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d₁ ⟶ dU₁} {sU₁ : dU₁ ⟶ f₁} {y : f₁ ⟶ e'}
    (hgτ : IsAdditiveQuotientPushforward (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map i ≫ t₁ ≫ sU₁ ≫ y) gτ)
    (hd₁ : d₁ = d₀) (hdU₁ : dU₁ = dU₀) (ht : HEq t₁ t)
    -- the inverse truncation comparison over the site
    {a₀ a₁ : Arrow (Sheaf J AddCommGrpCat.{w})} {s₁ : a₁ ⟶ a₀} {i' : a₀ ⟶ a₁}
    (hi : s₁ ≫ i' = 𝟙 a₁) (ha₀ : a₀ = d') (ha₁ : a₁ = d₁) (hi' : HEq i' i)
    -- the inverse change of complexes
    {b₀ b₁ : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} {y' : b₁ ⟶ b₀} {χ : b₀ ⟶ b₁}
    (hy : y' ≫ χ = 𝟙 b₁) (hb₀ : b₀ = e') (hb₁ : b₁ = f₁) (hy' : HEq y' y)
    -- the comparison over the site
    {d d₂ : Arrow (Sheaf J AddCommGrpCat.{w})} {g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J d₂)
      (quotientPicardRestriction J d) (quotientPicardRestriction J d₂)}
    {s : d ⟶ d₂} (hg : IsAdditiveQuotientPushforward J s g)
    (hd : d = a₁) (hd₂ : d₂ = a₀) (hs : HEq s s₁)
    -- the comparison over the slice
    {dU f' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} {gU : (PicardStackDiagram.ofArrow (J.over U) dU).Hom (PicardStackDiagram.ofArrow (J.over U) f')
      (quotientPicardRestriction (J.over U) dU) (quotientPicardRestriction (J.over U) f')}
    {sU : dU ⟶ f'} (hgU : IsAdditiveQuotientPushforward (J.over U) sU gU)
    (hdU : dU = dU₁) (hf' : f' = f₁) (hsU : HEq sU sU₁)
    -- the change of complexes
    {e₃ f₃ : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} {gχ : (PicardStackDiagram.ofArrow (J.over U) e₃).Hom (PicardStackDiagram.ofArrow (J.over U) f₃)
      (quotientPicardRestriction (J.over U) e₃) (quotientPicardRestriction (J.over U) f₃)}
    {χ₃ : e₃ ⟶ f₃} (hgχ : IsAdditiveQuotientPushforward (J.over U) χ₃ gχ)
    (he₃ : e₃ = b₀) (hf₃ : f₃ = b₁) (hχ : HEq χ₃ χ)
    -- the diagrams of the statement
    {H₃ : PicardStackDiagram Cᵒᵖ} {h₃ : H₃.Transition}
    (hH₃ : (⟨H₃, h₃⟩ : Σ P : PicardStackDiagram Cᵒᵖ, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J d₂, quotientPicardRestriction J d₂⟩)
    {He : PicardStackDiagram (Over U)ᵒᵖ} {he : He.Transition}
    (hHe : (⟨He, he⟩ : Σ P : PicardStackDiagram (Over U)ᵒᵖ, P.Transition) =
      ⟨PicardStackDiagram.ofArrow (J.over U) e₃, quotientPicardRestriction (J.over U) e₃⟩)
    {Hf : PicardStackDiagram (Over U)ᵒᵖ} {hf : Hf.Transition}
    (hHf : (⟨Hf, hf⟩ : Σ P : PicardStackDiagram (Over U)ᵒᵖ, P.Transition) =
      ⟨PicardStackDiagram.ofArrow (J.over U) f', quotientPicardRestriction (J.over U) f'⟩)
    {gχ₂ : He.Hom Hf he hf} (hgχ₂ : HEq gχ₂ gχ)
    {ηd : ((PicardStackDiagram.ofArrow J d₀).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d₀))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d₀))
      (quotientPicardRestriction (J.over U) _)}
    (hηd : quotientPicardSliceTensorLaw J U d₀ ηd)
    {ηd' : ((PicardStackDiagram.ofArrow J d').reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d'))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d'))
      (quotientPicardRestriction (J.over U) _)}
    (hηd' : quotientPicardSliceTensorLaw J U d' ηd')
    {q : (H₃.reindex (Over.forget U).op).Hom He
      (PicardStackDiagram.reindexTransition (Over.forget U).op h₃) he}
    {Q₀ : Type (max u v (w + 1))} {q₀ : Q₀} (hq₀ : HEq q q₀) (hq : HEq q₀ (ηd'.comp gτ))
    {P : PicardStackDiagram Cᵒᵖ} {hP : P.Transition} {P' : PicardStackDiagram (Over U)ᵒᵖ}
    {hP' : P'.Transition}
    {η : P.Hom (PicardStackDiagram.ofArrow J d) hP (quotientPicardRestriction J d)}
    {η₀ : P.Hom (PicardStackDiagram.ofArrow J d₀) hP (quotientPicardRestriction J d₀)}
    (hη : HEq η η₀)
    {c : P.Hom (PicardStackDiagram.ofArrow J d₂) hP (quotientPicardRestriction J d₂)}
    (hc : c.IsIsomorphic (η.comp g))
    {c₀ : P.Hom H₃ hP h₃}
    (hc₀ : HEq c c₀)
    {ηU : P'.Hom (PicardStackDiagram.ofArrow (J.over U) dU) hP' (quotientPicardRestriction _ dU)}
    {ηU₀ : P'.Hom (PicardStackDiagram.ofArrow (J.over U) dU₀) hP'
      (quotientPicardRestriction _ dU₀)}
    (hηU : HEq ηU ηU₀)
    {cU : P'.Hom (PicardStackDiagram.ofArrow (J.over U) f') hP' (quotientPicardRestriction _ f')}
    (hcU : cU.IsIsomorphic (ηU.comp gU))
    {cU₀ : P'.Hom Hf hP' hf}
    (hcU₀ : HEq cU cU₀)
    {R : PicardStackDiagram (Over U)ᵒᵖ} {hR : R.Transition}
    {κ : R.Hom (P.reindex (Over.forget U).op) hR
      (PicardStackDiagram.reindexTransition (Over.forget U).op hP)}
    {a : R.Hom P' hR hP'}
    (ha : (a.comp ηU₀).IsIsomorphic
      ((κ.comp ((η₀.reindex (Over.forget U).op).comp ηd)).comp gt)) :
    (a.comp cU₀).IsIsomorphic
      (κ.comp (((c₀.reindex (Over.forget U).op).comp q).comp gχ₂)) := by
  subst hd₁ hdU₁ ha₀ ha₁ hb₀ hb₁ hd hd₂ hdU hf' he₃ hf₃
  obtain ⟨rfl, h₃'⟩ := Sigma.mk.inj_iff.1 hH₃
  obtain rfl := eq_of_heq h₃'
  obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.1 hHe
  obtain rfl := eq_of_heq he'
  obtain ⟨rfl, hf''⟩ := Sigma.mk.inj_iff.1 hHf
  obtain rfl := eq_of_heq hf''
  obtain rfl := eq_of_heq hi'
  obtain rfl := eq_of_heq hy'
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hsU
  obtain rfl := eq_of_heq hχ
  obtain rfl := eq_of_heq hgχ₂
  obtain rfl := eq_of_heq hη
  obtain rfl := eq_of_heq hηU
  obtain rfl := eq_of_heq hc₀
  obtain rfl := eq_of_heq hcU₀
  have h : t₁ ≫ sU = (J.overPullback AddCommGrpCat.{w} U).mapArrow.map s ≫
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map i' ≫ t₁ ≫ sU ≫ y') ≫ χ₃ := by
    simp only [Category.assoc, hy, Category.comp_id]
    rw [← Functor.map_comp_assoc, hi, CategoryTheory.Functor.map_id, Category.id_comp]
  exact slice_underlying_isIsomorphic _ h hg hgt hgU hgτ hgχ hηd hηd' (eq_of_heq (hq₀.trans hq)) hc hcU ha

/-- Equal arrows of sheaves have the same quotient diagram with its transition maps. -/
theorem sigma_ofArrow_congr {D : Type*} [Category* D] (J' : GrothendieckTopology D)
    [∀ V : D, HasWeakSheafify (J'.over V) (Type w)]
    [∀ V : D, (J'.over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J' AddCommGrpCat.{w})} (h : d = e) :
    (⟨PicardStackDiagram.ofArrow J' d, quotientPicardRestriction J' d⟩ :
      Σ P : PicardStackDiagram Dᵒᵖ, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J' e, quotientPicardRestriction J' e⟩ := by
  subst h
  rfl

/-- Good truncation of a transported complex does not depend on the chosen zero morphisms, on
objects and on morphisms. -/
theorem transportedGoodTruncationArrow_zero_independent {A : Type*} [Category* A]
    (z z₁ z₂ : HasZeroMorphisms A) [hK₁ : @HasKernels A _ z₁] [hC₁ : @HasCokernels A _ z₁]
    [hK₂ : @HasKernels A _ z₂] [hC₂ : @HasCokernels A _ z₂] :
    (∀ K : @HomologicalComplex ℤ A _ z (.up ℤ),
      (@transportedGoodTruncationArrow A _ z z₁ hK₁ hC₁).obj K =
        (@transportedGoodTruncationArrow A _ z z₂ hK₂ hC₂).obj K) ∧
    ∀ {K L : @HomologicalComplex ℤ A _ z (.up ℤ)} (f : K ⟶ L),
      HEq ((@transportedGoodTruncationArrow A _ z z₁ hK₁ hC₁).map f)
        ((@transportedGoodTruncationArrow A _ z z₂ hK₂ hC₂).map f) := by
  obtain rfl : z₁ = z₂ := Subsingleton.elim _ _
  exact ⟨fun _ => rfl, fun _ => HEq.rfl⟩

end HodgeAtoms.Stack
