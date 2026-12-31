module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_underlying
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_pure_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.restriction_square.api

/-!
# The restriction square of underlying quotient diagrams over a slice
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  {U : C} [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

/-- Comparisons of scalar diagrams with quotient diagrams, over a site and over a slice, form a
restriction square when they are presented by pushforwards along the good truncations and the
slice transport satisfies the section law. -/
theorem isRestrictionSquare_slice_of_heq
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
    {O : Sheaf J RingCat.{w}}
    {P : PicardStackDiagram.{_, _, max u v (w + 1), max u v w} (Grothendieck (scalarMonoids O.obj))}
    {hP : P.Transition}
    {P' : PicardStackDiagram.{_, _, max u v (w + 1), max u v w}
      (Grothendieck (scalarMonoids (O.over U).obj))} {hP' : P'.Transition}
    {η : (P.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom (PicardStackDiagram.ofArrow J d) (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection O.obj).toFunctor hP) (quotientPicardRestriction J d)}
    {η₀ : (P.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom (PicardStackDiagram.ofArrow J d₀) (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection O.obj).toFunctor hP) (quotientPicardRestriction J d₀)}
    (hη : HEq η η₀)
    {c : (P.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom (PicardStackDiagram.ofArrow J d₂) (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection O.obj).toFunctor hP) (quotientPicardRestriction J d₂)}
    (hc : c.IsIsomorphic (η.comp g))
    {c₀ : (P.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom H₃ (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection O.obj).toFunctor hP) h₃}
    (hc₀ : HEq c c₀)
    {ηU : (P'.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).Hom (PicardStackDiagram.ofArrow (J.over U) dU) (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor hP') (quotientPicardRestriction _ dU)}
    {ηU₀ : (P'.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).Hom (PicardStackDiagram.ofArrow (J.over U) dU₀) (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor hP')
      (quotientPicardRestriction _ dU₀)}
    (hηU : HEq ηU ηU₀)
    {cU : (P'.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).Hom (PicardStackDiagram.ofArrow (J.over U) f') (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor hP') (quotientPicardRestriction _ f')}
    (hcU : cU.IsIsomorphic (ηU.comp gU))
    {cU₀ : (P'.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).Hom Hf (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor hP') hf}
    (hcU₀ : HEq cU cU₀)
    {a : (P.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).Hom P'
      (PicardStackDiagram.reindexTransition
        (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op) hP) hP'}
    (ha : PicardStackMorphism.IsIsomorphic
      ((a.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).comp ηU₀)
      (((slicePureComparison O U P hP).comp ((η₀.reindex (Over.forget U).op).comp ηd)).comp gt)) :
    PicardStackDiagram.IsRestrictionSquare (Over.forget U).op
      (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op) (multiplicativeScalarRestrictionSection O.obj).toFunctor (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor
      P P' H₃ He Hf a cU₀ c₀ q gχ₂ := by
  have key : PicardStackMorphism.IsIsomorphic
      ((a.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).comp cU₀)
      ((slicePureComparison O U P hP).comp
        (((c₀.reindex (Over.forget U).op).comp q).comp gχ₂)) := by
    exact slice_underlying_isIsomorphic_of_heq
      (P := P.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor)
      (hP := PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection O.obj).toFunctor hP)
      (P' := P'.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor)
      (hP' := PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor hP')
      (R := (P.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor)
      (hR := PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor (PicardStackDiagram.reindexTransition
        (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op) hP))
      (κ := slicePureComparison O U P hP) (a := a.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor) (η := η) (η₀ := η₀)
      (c := c) (c₀ := c₀) (ηU := ηU) (ηU₀ := ηU₀) (cU := cU) (cU₀ := cU₀) (q := q) (gχ₂ := gχ₂)
      hgt hgτ hd₁ hdU₁ ht hi ha₀ ha₁ hi' hy hb₀ hb₁ hy' hg hd
      hd₂ hs hgU hdU hf' hsU hgχ he₃ hf₃ hχ hH₃ hHe hHf hgχ₂ hηd hηd' hq₀ hq hη hc hc₀ hηU hcU
      hcU₀ ha
  exact PicardStackDiagram.isRestrictionSquare_slice a cU₀ c₀ q gχ₂ key

end HodgeAtoms.Stack
