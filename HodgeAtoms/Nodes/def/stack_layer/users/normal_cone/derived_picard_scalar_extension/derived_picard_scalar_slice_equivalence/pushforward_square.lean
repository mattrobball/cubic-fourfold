module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

section Square

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- The comparison of the two composites of pushforwards along a commuting square of chain maps,
with its value on the images of sections. -/
theorem QuotientObject.exists_pushforward_square
    {A B A₁ B₁ A₂ B₂ A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d₁ : A₁ ⟶ B₁}
    {d₂ : A₂ ⟶ B₂} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A₁) (φ₁ : B ⟶ B₁) (hφ : d ≫ φ₁ = φ₀ ≫ d₁)
    (ψ₀ : A₁ ⟶ A') (ψ₁ : B₁ ⟶ B') (hψ : d₁ ≫ ψ₁ = ψ₀ ≫ d')
    (φ'₀ : A ⟶ A₂) (φ'₁ : B ⟶ B₂) (hφ' : d ≫ φ'₁ = φ'₀ ≫ d₂)
    (ψ'₀ : A₂ ⟶ A') (ψ'₁ : B₂ ⟶ B') (hψ' : d₂ ≫ ψ'₁ = ψ'₀ ≫ d')
    (h₀ : φ₀ ≫ ψ₀ = φ'₀ ≫ ψ'₀) (h₁ : φ₁ ≫ ψ₁ = φ'₁ ≫ ψ'₁) :
    ∃ ρ : QuotientObject.pushforward φ₀ φ₁ hφ ⋙ QuotientObject.pushforward ψ₀ ψ₁ hψ ≅
        QuotientObject.pushforward φ'₀ φ'₁ hφ' ⋙ QuotientObject.pushforward ψ'₀ ψ'₁ hψ',
      ∀ (x : QuotientObject J A B d) (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
        (ρ.hom.app x).toIso.hom.hom.hom.app (op X)
          ((((QuotientObject.pushforward φ₀ φ₁ hφ).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op X)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p)) =
          (((QuotientObject.pushforward φ'₀ φ'₁ hφ').obj x).torsor.toMap
            ((abelianSheafToGrpSheaf J).map ψ'₀)).hom.app (op X)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ'₀)).hom.app (op X) p) := by
  obtain ⟨_, c, _, _, _, _, _, hc⟩ := QuotientObject.pushforward_coherence (J := J)
  have key : ∀ {A₃ B₃ : Sheaf J AddCommGrpCat.{w}} {d₃ : A₃ ⟶ B₃}
      (φ₀ : A ⟶ A₃) (φ₁ : B ⟶ B₃) (hφ : d ≫ φ₁ = φ₀ ≫ d₃)
      (ψ₀ : A₃ ⟶ A') (ψ₁ : B₃ ⟶ B') (hψ : d₃ ≫ ψ₁ = ψ₀ ≫ d')
      (x : QuotientObject J A B d) (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
      ((c φ₀ φ₁ hφ ψ₀ ψ₁ hψ).inv.app x).toIso.hom.hom.hom.app (op X)
          ((((QuotientObject.pushforward φ₀ φ₁ hφ).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op X)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p)) =
        (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (φ₀ ≫ ψ₀))).hom.app (op X) p := by
    intro A₃ B₃ d₃ φ₀ φ₁ hφ ψ₀ ψ₁ hψ x X p
    have h := hc φ₀ φ₁ hφ ψ₀ ψ₁ hψ x X p 0 0
    have hz : ∀ D : Sheaf J AddCommGrpCat.{w},
        Multiplicative.ofAdd (0 : D.obj.obj (op X)) = 1 := fun _ => rfl
    simp only [map_zero, add_zero, hz, map_one, one_smul] at h
    exact h
  have e : QuotientObject.pushforward (d := d) (d' := d') (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
        (by rw [← Category.assoc, hφ, Category.assoc, hψ, Category.assoc]) =
      QuotientObject.pushforward (φ'₀ ≫ ψ'₀) (φ'₁ ≫ ψ'₁)
        (by rw [← Category.assoc, hφ', Category.assoc, hψ', Category.assoc]) :=
    QuotientObject.pushforward_congr h₀ h₁ _ _
  have he : ∀ (χ₀ χ'₀ : A ⟶ A') (χ₁ χ'₁ : B ⟶ B') (k : d ≫ χ₁ = χ₀ ≫ d')
      (k' : d ≫ χ'₁ = χ'₀ ≫ d') (_ : χ₀ = χ'₀) (_ : χ₁ = χ'₁)
      (e : QuotientObject.pushforward χ₀ χ₁ k = QuotientObject.pushforward χ'₀ χ'₁ k')
      (x : QuotientObject J A B d) (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
      ((eqToHom e).app x).toIso.hom.hom.hom.app (op X)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀)).hom.app (op X) p) =
        (x.torsor.toMap ((abelianSheafToGrpSheaf J).map χ'₀)).hom.app (op X) p := by
    intro χ₀ χ'₀ χ₁ χ'₁ k k' r₀ r₁ e x X p
    subst r₀ r₁
    rfl
  refine ⟨(c φ₀ φ₁ hφ ψ₀ ψ₁ hψ).symm ≪≫ eqToIso e ≪≫ c φ'₀ φ'₁ hφ' ψ'₀ ψ'₁ hψ',
    fun x X p => ?_⟩
  have hinv := congrArg (fun k => k.toIso.hom.hom.hom.app (op X)
      ((((QuotientObject.pushforward φ'₀ φ'₁ hφ').obj x).torsor.toMap
        ((abelianSheafToGrpSheaf J).map ψ'₀)).hom.app (op X)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ'₀)).hom.app (op X) p)))
    ((c φ'₀ φ'₁ hφ' ψ'₀ ψ'₁ hψ').inv_hom_id_app x)
  refine Eq.trans ?_ hinv
  refine congrArg (((c φ'₀ φ'₁ hφ' ψ'₀ ψ'₁ hψ').hom.app x).toIso.hom.hom.hom.app (op X)) ?_
  refine Eq.trans ?_ (key φ'₀ φ'₁ hφ' ψ'₀ ψ'₁ hψ' x X p).symm
  refine Eq.trans ?_ (he _ _ _ _ _ _ h₀ h₁ e x X p)
  exact congrArg (((eqToHom e).app x).toIso.hom.hom.hom.app (op X)) (key φ₀ φ₁ hφ ψ₀ ψ₁ hψ x X p)

end Square

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

section Fibre

variable {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
  (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d')

/-- The pushforward over the slice at `U` along the restriction of a chain map. -/
noncomputable abbrev sliceChainPushforward (U : C) :
    sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U :=
  QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat.{w} U).map φ₀)
    ((J.overPullback AddCommGrpCat.{w} U).map φ₁)
    (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk h)).w)

/-- The image of a section in the pushforward, for a functor equal to the pushforward. -/
noncomputable def pushforwardSectionOf {U : C}
    {G : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
    (hG : G = sliceChainPushforward φ₀ φ₁ h U) (y : sliceQuotientObjects J A B d U) (W : Over U)
    (p : y.torsor.sheaf.obj.obj (op W)) : (G.obj y).torsor.sheaf.obj.obj (op W) :=
  ((eqToHom hG.symm).app y).toIso.hom.hom.hom.app (op W)
    ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      ((J.overPullback AddCommGrpCat.{w} U).map φ₀))).hom.app (op W) p)

/-- For the pushforward itself, the image of a section is given by the canonical map. -/
theorem pushforwardSectionOf_rfl {U : C} (y : sliceQuotientObjects J A B d U) (W : Over U)
    (p : y.torsor.sheaf.obj.obj (op W)) :
    pushforwardSectionOf φ₀ φ₁ h rfl y W p =
      (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        ((J.overPullback AddCommGrpCat.{w} U).map φ₀))).hom.app (op W) p := by
  rfl

/-- The image of a section is natural. -/
theorem pushforwardSectionOf_map {U : C}
    {G : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
    (hG : G = sliceChainPushforward φ₀ φ₁ h U) {y y' : sliceQuotientObjects J A B d U}
    (f : y ⟶ y') (W : Over U) (p : y.torsor.sheaf.obj.obj (op W)) :
    (G.map f).toIso.hom.hom.hom.app (op W) (pushforwardSectionOf φ₀ φ₁ h hG y W p) =
      pushforwardSectionOf φ₀ φ₁ h hG y' W (f.toIso.hom.hom.hom.app (op W) p) := by
  subst hG
  rw [pushforwardSectionOf_rfl, pushforwardSectionOf_rfl]
  have hmap : ((sliceChainPushforward φ₀ φ₁ h U).map f).toIso.hom =
      f.pushforwardCarrierMap ((J.overPullback AddCommGrpCat.{w} U).map φ₀) :=
    QuotientObject.pushforward_map_hom (J := J.over U) _ _ _ f
  rw [hmap]
  exact congrArg (fun k => k.hom.app (op W) p)
    (QuotientIso.pushforwardCarrierMap_toMap (J := J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).map φ₀) f)

end Fibre

/-- The image of a section unfolds to the canonical map to the pushforward torsor. -/
theorem pushforwardSectionOf_eq {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U : C}
    {G : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
    (hG : G = sliceChainPushforward φ₀ φ₁ h U) (y : sliceQuotientObjects J A B d U) (W : Over U)
    (p : y.torsor.sheaf.obj.obj (op W)) :
    pushforwardSectionOf φ₀ φ₁ h hG y W p =
      ((eqToHom hG.symm).app y).toIso.hom.hom.hom.app (op W)
        ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          ((J.overPullback AddCommGrpCat.{w} U).map φ₀))).hom.app (op W) p) := by
  rfl


end HodgeAtoms.Stack
