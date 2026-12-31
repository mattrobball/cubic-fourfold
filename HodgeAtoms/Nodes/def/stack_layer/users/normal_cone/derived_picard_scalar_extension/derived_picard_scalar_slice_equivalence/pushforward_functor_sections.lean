module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

private theorem exists_pushforward_id_iso {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    (φ₀ : A ⟶ A) (φ₁ : B ⟶ B) (hφ : d ≫ φ₁ = φ₀ ≫ d) (h₀ : φ₀ = 𝟙 A) (h₁ : φ₁ = 𝟙 B) :
    ∃ ρ : QuotientObject.pushforward φ₀ φ₁ hφ ≅ 𝟭 (QuotientObject J A B d),
      ∀ (x : QuotientObject J A B d) (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
        (ρ.hom.app x).toIso.hom.hom.hom.app (op X)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p) = p := by
  subst h₀ h₁
  obtain ⟨ι, _, _, _, _, _, hι, _⟩ := QuotientObject.pushforward_coherence (J := J)
  refine ⟨ι d, fun x X p => ?_⟩
  exact (congrArg (((ι d).hom.app x).toIso.hom.hom.hom.app (op X)) (hι d x X p).symm).trans
    (congrArg (fun k => k.toIso.hom.hom.hom.app (op X) p) ((ι d).inv_hom_id_app x))

private theorem exists_pushforward_comp_iso {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B')
    (hφ : d ≫ φ₁ = φ₀ ≫ d') (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (hψ : d' ≫ ψ₁ = ψ₀ ≫ d'')
    (χ₀ : A ⟶ A'') (χ₁ : B ⟶ B'') (hχ : d ≫ χ₁ = χ₀ ≫ d'') (h₀ : χ₀ = φ₀ ≫ ψ₀)
    (h₁ : χ₁ = φ₁ ≫ ψ₁) :
    ∃ ρ : QuotientObject.pushforward χ₀ χ₁ hχ ≅
        QuotientObject.pushforward φ₀ φ₁ hφ ⋙ QuotientObject.pushforward ψ₀ ψ₁ hψ,
      ∀ (x : QuotientObject J A B d) (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
        (ρ.hom.app x).toIso.hom.hom.hom.app (op X)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀)).hom.app (op X) p) =
          (((QuotientObject.pushforward φ₀ φ₁ hφ).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op X)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p) := by
  subst h₀ h₁
  obtain ⟨_, c, _, _, _, _, _, hc⟩ := QuotientObject.pushforward_coherence (J := J)
  refine ⟨c φ₀ φ₁ hφ ψ₀ ψ₁ hψ, fun x X p => ?_⟩
  have h := hc φ₀ φ₁ hφ ψ₀ ψ₁ hψ x X p 0 0
  have hz : ∀ D : Sheaf J AddCommGrpCat.{w},
      Multiplicative.ofAdd (0 : D.obj.obj (op X)) = 1 := fun _ => rfl
  simp only [map_zero, add_zero, hz, map_one, one_smul] at h
  exact (congrArg (((c φ₀ φ₁ hφ ψ₀ ψ₁ hψ).hom.app x).toIso.hom.hom.hom.app (op X)) h.symm).trans
    (congrArg (fun k => k.toIso.hom.hom.hom.app (op X)
      ((((QuotientObject.pushforward φ₀ φ₁ hφ).obj x).torsor.toMap
        ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op X)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p)))
      ((c φ₀ φ₁ hφ ψ₀ ψ₁ hψ).inv_hom_id_app x))

end General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

private theorem exists_section_id_iso {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    (φ₀ : A ⟶ A) (φ₁ : B ⟶ B) (h : d ≫ φ₁ = φ₀ ≫ d) (h₀ : φ₀ = 𝟙 A) (h₁ : φ₁ = 𝟙 B) {U : C}
    {G : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U}
    (hG : G = sliceChainPushforward φ₀ φ₁ h U) (y : sliceQuotientObjects J A B d U) :
    ∃ i : G.obj y ≅ y, ∀ (W : Over U) (p : y.torsor.sheaf.obj.obj (op W)),
      i.hom.toIso.hom.hom.hom.app (op W) (pushforwardSectionOf φ₀ φ₁ h hG y W p) = p := by
  subst hG
  simp only [pushforwardSectionOf_rfl]
  obtain ⟨ρ, hρ⟩ := exists_pushforward_id_iso (J := J.over U)
    ((J.overPullback AddCommGrpCat.{w} U).map φ₀) ((J.overPullback AddCommGrpCat.{w} U).map φ₁)
    (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk h)).w)
    ((congrArg _ h₀).trans (CategoryTheory.Functor.map_id _ _)) ((congrArg _ h₁).trans (CategoryTheory.Functor.map_id _ _))
  exact ⟨ρ.app y, fun W p => hρ y W p⟩

private theorem exists_section_comp_iso {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B')
    (hφ : d ≫ φ₁ = φ₀ ≫ d') (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (hψ : d' ≫ ψ₁ = ψ₀ ≫ d'')
    (χ₀ : A ⟶ A'') (χ₁ : B ⟶ B'') (hχ : d ≫ χ₁ = χ₀ ≫ d'') (h₀ : χ₀ = φ₀ ≫ ψ₀)
    (h₁ : χ₁ = φ₁ ≫ ψ₁) {U : C}
    {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
    {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
    {K : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A'' B'' d'' U}
    (hF : F = sliceChainPushforward φ₀ φ₁ hφ U) (hG : G = sliceChainPushforward ψ₀ ψ₁ hψ U)
    (hK : K = sliceChainPushforward χ₀ χ₁ hχ U) (y : sliceQuotientObjects J A B d U) :
    ∃ i : K.obj y ≅ G.obj (F.obj y), ∀ (W : Over U) (p : y.torsor.sheaf.obj.obj (op W)),
      i.hom.toIso.hom.hom.hom.app (op W) (pushforwardSectionOf χ₀ χ₁ hχ hK y W p) =
        pushforwardSectionOf ψ₀ ψ₁ hψ hG (F.obj y) W (pushforwardSectionOf φ₀ φ₁ hφ hF y W p) := by
  subst hF hG hK
  simp only [pushforwardSectionOf_rfl]
  obtain ⟨ρ, hρ⟩ := exists_pushforward_comp_iso (J := J.over U)
    ((J.overPullback AddCommGrpCat.{w} U).map φ₀) ((J.overPullback AddCommGrpCat.{w} U).map φ₁)
    (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk hφ)).w)
    ((J.overPullback AddCommGrpCat.{w} U).map ψ₀) ((J.overPullback AddCommGrpCat.{w} U).map ψ₁)
    (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk hψ)).w)
    ((J.overPullback AddCommGrpCat.{w} U).map χ₀) ((J.overPullback AddCommGrpCat.{w} U).map χ₁)
    (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk hχ)).w)
    ((congrArg _ h₀).trans (CategoryTheory.Functor.map_comp _ _ _)) ((congrArg _ h₁).trans (CategoryTheory.Functor.map_comp _ _ _))
  exact ⟨ρ.app y, fun W p => (hρ y W p).trans
    (pushforwardSectionOf_rfl ψ₀ ψ₁ hψ _ W _).symm⟩

/-- The pushforward along the identity is isomorphic to the identity on objects, by an isomorphism
undoing the map on sections. -/
theorem IsAdditiveQuotientPushforward.exists_id_iso {d : Arrow (Sheaf J AddCommGrpCat.{w})}
    {sq : d ⟶ d} (hsq : sq = 𝟙 d)
    {g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J d)
      (quotientPicardRestriction J d) (quotientPicardRestriction J d)}
    (hg : IsAdditiveQuotientPushforward J sq g) {U : C}
    (y : sliceQuotientObjects J d.left d.right d.hom U) :
    ∃ i : (show sliceQuotientObjects J d.left d.right d.hom U from
        (g.toStrongTrans.app ⟨op U⟩).toFunctor.obj y) ≅ y,
      ∀ (W : Over U) (p : y.torsor.sheaf.obj.obj (op W)),
        i.hom.toIso.hom.hom.hom.app (op W) (hg.sectionMap y W p) = p :=
  exists_section_id_iso sq.left sq.right sq.w.symm (congrArg (fun s : d ⟶ d => s.left) hsq)
    (congrArg (fun s : d ⟶ d => s.right) hsq) (hg.app_eq U) y

/-- The pushforward along a composite is isomorphic to the composite of the pushforwards on
objects, by an isomorphism carrying the map on sections to the composite of the maps on
sections. -/
theorem IsAdditiveQuotientPushforward.exists_comp_iso {d e k : Arrow (Sheaf J AddCommGrpCat.{w})}
    {f : d ⟶ e} {f' : e ⟶ k} {f'' : d ⟶ k} (hf : f'' = f ≫ f')
    {g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)}
    {g' : (PicardStackDiagram.ofArrow J e).Hom (PicardStackDiagram.ofArrow J k)
      (quotientPicardRestriction J e) (quotientPicardRestriction J k)}
    {g'' : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J k)
      (quotientPicardRestriction J d) (quotientPicardRestriction J k)}
    (hg : IsAdditiveQuotientPushforward J f g) (hg' : IsAdditiveQuotientPushforward J f' g')
    (hg'' : IsAdditiveQuotientPushforward J f'' g'') {U : C}
    (y : sliceQuotientObjects J d.left d.right d.hom U) :
    ∃ i : (show sliceQuotientObjects J k.left k.right k.hom U from
        (g''.toStrongTrans.app ⟨op U⟩).toFunctor.obj y) ≅
        (g'.toStrongTrans.app ⟨op U⟩).toFunctor.obj ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj y),
      ∀ (W : Over U) (p : y.torsor.sheaf.obj.obj (op W)),
        i.hom.toIso.hom.hom.hom.app (op W) (hg''.sectionMap y W p) =
          hg'.sectionMap (U := U) ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj y) W
            (hg.sectionMap y W p) :=
  exists_section_comp_iso f.left f.right f.w.symm f'.left f'.right f'.w.symm f''.left f''.right
    f''.w.symm (congrArg (fun s : d ⟶ k => s.left) hf) (congrArg (fun s : d ⟶ k => s.right) hf)
    (hg.app_eq U) (hg'.app_eq U) (hg''.app_eq U) y

end HodgeAtoms.Stack
