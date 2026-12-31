module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment.uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w ux vx ud vd uB vB wB uC vC wC

/-- Composition of heterogeneously equal strong transformations between
pseudofunctors. -/
theorem strongTrans_heq_comp
    {B : Type uB} [Bicategory.{wB, vB} B]
    {C : Type uC} [Bicategory.{wC, vC} C]
    {P Q R P' Q' R' : Pseudofunctor B C}
    (hP : P = P') (hQ : Q = Q') (hR : R = R')
    {a : P ⟶ Q} {a' : P' ⟶ Q'} (ha : HEq a a')
    {b : Q ⟶ R} {b' : Q' ⟶ R'} (hb : HEq b b') :
    HEq (a ≫ b) (a' ≫ b') := by
  cases hP
  cases hQ
  cases hR
  rw [eq_of_heq ha, eq_of_heq hb]

/-- Transport an isomorphism of strong transformations across heterogeneous
equalities of the domain and codomain pseudofunctors. -/
theorem strongTrans_iso_transport
    {B : Type uB} [Bicategory.{wB, vB} B]
    {C : Type uC} [Bicategory.{wC, vC} C]
    {P Q P' Q' : Pseudofunctor B C}
    (hP : P = P') (hQ : Q = Q')
    {η : P ⟶ Q} {θ : P' ⟶ Q'} (hη : HEq η θ)
    {θ₂ : P' ⟶ Q'}
    (e : Pseudofunctor.StrongTrans.Modification θ θ₂)
    (he : ∀ a, IsIso (e.app a))
    {η₂ : P ⟶ Q} (hη₂ : HEq η₂ θ₂) :
    Nonempty (η ≅ η₂) := by
  cases hP
  cases hQ
  let θiso : θ ≅ θ₂ := Pseudofunctor.StrongTrans.isoMk
    (fun a => @asIso _ _ _ _ (e.app a) (he a))
    (fun {a b} f => e.naturality f)
  exact ⟨eqToIso (eq_of_heq hη) ≪≫ θiso ≪≫ (eqToIso (eq_of_heq hη₂)).symm⟩

set_option quotPrecheck false in
local notation "Xₛ(" F ", " hF ", " hStk ")" => StackOver.ofSlice F hF hStk
set_option quotPrecheck false in
local notation "Mₑ(" F ", " hF ", " hStk ")" =>
  SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Xₛ(F, hF, hStk).X.toSchPseudofunctor))
set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "M𝒻(" site ")" =>
  SheafOfModules.{1} (ringCatSheaf (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))

/-- If three derived Picard assignments `map₁`, `map₂`, `map₃` induce isomorphic
localized maps on every arrow, then on an arrow `f₃ = f₁ ≫ f₂`, the map of `map₃`
is isomorphic to the composite of the maps of `map₁` and `map₂`. -/
theorem derivedPicardAssignment_map_comp_isIsomorphic
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {X : Type ux} {D : Type ud} [Category.{vx} X] [Category.{vd} D]
    {trunc : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})} {Q : X ⥤ D}
    {H : X → PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ}
    {h : ∀ K, (H K).Transition}
    {map₁ map₂ map₃ : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {chain₁ chain₂ chain₃ : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    (h₁ : IsDerivedPicardAssignment J trunc Q H h (@map₁) (@chain₁))
    (h₂ : IsDerivedPicardAssignment J trunc Q H h (@map₂) (@chain₂))
    (h₃ : IsDerivedPicardAssignment J trunc Q H h (@map₃) (@chain₃))
    (hρ : ∀ {K L : X} (f : Q.obj K ⟶ Q.obj L),
      ∃ (P : X) (α : P ⟶ K) (ψ : P ⟶ L),
        IsIso (Q.map α) ∧ Q.map α ≫ f = Q.map ψ)
    {K₁ K₂ K₃ : X} (f₁ : Q.obj K₁ ⟶ Q.obj K₂) (f₂ : Q.obj K₂ ⟶ Q.obj K₃)
    (f₃ : Q.obj K₁ ⟶ Q.obj K₃) (hf : f₃ = f₁ ≫ f₂) :
    (map₃ f₃).IsIsomorphic ((map₁ f₁).comp (map₂ f₂)) := by
  have h31 : (map₃ f₃).IsIsomorphic (map₁ f₃) :=
    IsDerivedPicardAssignment.maps_isIsomorphic J h₃ h₁ hρ f₃
  have hcomp : (map₁ (f₁ ≫ f₂)).IsIsomorphic ((map₁ f₁).comp (map₁ f₂)) :=
    h₁.2.2.2.2.1 f₁ f₂
  have h12 : (map₁ f₂).IsIsomorphic (map₂ f₂) :=
    IsDerivedPicardAssignment.maps_isIsomorphic J h₁ h₂ hρ f₂
  have hcomp' : ((map₁ f₁).comp (map₁ f₂)).IsIsomorphic
      ((map₁ f₁).comp (map₂ f₂)) :=
    PicardStackMorphism.IsIsomorphic.comp
      (PicardStackMorphism.IsIsomorphic.refl (map₁ f₁)) h12
  refine h31.trans ?_
  rw [hf]
  exact hcomp.trans hcomp'

/-- Composition of derived-dual Picard maps: if `α`, `β`, `γ` are derived-dual Picard
maps for `φ`, `ψ`, and `ψ ≫ φ`, then `γ` is isomorphic as a strong transformation
to `α ≫ β`. -/
theorem isDerivedDualPicardMap_comp
    {S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Mₑ(F, hF, hStk)]
    [HasDerivedCategory.{1} M𝒻(site)]
    [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]
    (hX : IsDeligneMumford Xₛ(F, hF, hStk).X)
    (v : Sheaf.RingedToposMorphism
      (structureSheafCommRing Xₛ(F, hF, hStk).X.toSchPseudofunctor)
      (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))
    {D E L : DerivedCategory Mₑ(F, hF, hStk)}
    (ψ : D ⟶ E) (φ : E ⟶ L)
    {α : dmStackDualPicard F hF hStk site hX v L ⟶ dmStackDualPicard F hF hStk site hX v E}
    {β : dmStackDualPicard F hF hStk site hX v E ⟶ dmStackDualPicard F hF hStk site hX v D}
    {γ : dmStackDualPicard F hF hStk site hX v L ⟶ dmStackDualPicard F hF hStk site hX v D}
    (hα : IsDerivedDualPicardMap F hF hStk site hX v E L φ α)
    (hβ : IsDerivedDualPicardMap F hF hStk site hX v D E ψ β)
    (hγ : IsDerivedDualPicardMap F hF hStk site hX v D L (ψ ≫ φ) γ) :
    Nonempty (γ ≅ α ≫ β) := by
  let J := J𝒻(F, site)
  let f {X Y : DerivedCategory Mₑ(F, hF, hStk)} (χ : X ⟶ Y) :
      (DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).obj
        ((DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).objPreimage
          ((SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})).mapDerivedCategory.obj
            ((DmStackDualComplex F hF hStk site hX v
              (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
              (op Y)))) ⟶
      (DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).obj
        ((DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).objPreimage
          ((SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})).mapDerivedCategory.obj
            ((DmStackDualComplex F hF hStk site hX v
              (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
              (op X)))) :=
    ((DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).objObjPreimageIso
        ((SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})).mapDerivedCategory.obj
          ((DmStackDualComplex F hF hStk site hX v
            (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op Y)))).hom ≫
      (SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})).mapDerivedCategory.map
        ((DmStackDualComplex F hF hStk site hX v
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).map
          χ.op) ≫
      ((DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).objObjPreimageIso
        ((SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})).mapDerivedCategory.obj
          ((DmStackDualComplex F hF hStk site hX v
            (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op X)))).inv
  let fα := f φ
  let fβ := f ψ
  let fγ := f (ψ ≫ φ)
  have hρ : ∀ {K L : CochainComplex (Sheaf J𝒻(F, site) AddCommGrpCat.{1}) ℤ}
      (g : (DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).obj K ⟶
        (DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).obj L),
      ∃ (P : CochainComplex (Sheaf J𝒻(F, site) AddCommGrpCat.{1}) ℤ) (s : P ⟶ K) (t : P ⟶ L),
        IsIso ((DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).map s) ∧
          (DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).map s ≫ g =
            (DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).map t := by
    intro K L g
    obtain ⟨P, s, hs, t, hfac⟩ :=
      DerivedCategory.right_fac (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1}) g
    refine ⟨P, s, t, hs, ?_⟩
    letI : IsIso
        ((DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})).map s) := hs
    rw [hfac]
    exact IsIso.hom_inv_id_assoc _ _
  have hf : fγ = fα ≫ fβ := by
    dsimp only [fα, fβ, fγ, f]
    simp only [op_comp, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [isDerivedDualPicardMap_iff] at hα hβ hγ
  obtain ⟨mapsα, chainα, hAα, hhα⟩ := hα
  obtain ⟨mapsβ, chainβ, hAβ, hhβ⟩ := hβ
  obtain ⟨mapsγ, chainγ, hAγ, hhγ⟩ := hγ
  have hhα' : HEq α (mapsα fα).toStrongTrans := hhα
  have hhβ' : HEq β (mapsβ fβ).toStrongTrans := hhβ
  have hhγ' : HEq γ (mapsγ fγ).toStrongTrans := hhγ
  have chain_eq_γα :
      ∀ {K L : CochainComplex (Sheaf J𝒻(F, site) AddCommGrpCat.{1}) ℤ} (g : K ⟶ L),
        chainγ g = chainα g := by
    intro K L g
    obtain ⟨m₁, hm₁, h₁⟩ := hAγ.2.1 g
    obtain ⟨m₂, hm₂, h₂⟩ := hAα.2.1 g
    have hmeq : m₁ = m₂ := by
      obtain ⟨t₁, b₁, n₁⟩ := m₁
      obtain ⟨t₂, b₂, n₂⟩ := m₂
      obtain ⟨ht₁, hb₁⟩ := hm₁
      obtain ⟨ht₂, hb₂⟩ := hm₂
      have ht : t₁ = t₂ := ht₁.trans ht₂.symm
      subst ht
      congr 1
      funext U
      exact eq_of_heq ((hb₁ U).trans (hb₂ U).symm)
    exact eq_of_heq (h₁.trans ((heq_of_eq hmeq).trans h₂.symm))
  have chain_eq_αβ :
      ∀ {K L : CochainComplex (Sheaf J𝒻(F, site) AddCommGrpCat.{1}) ℤ} (g : K ⟶ L),
        chainα g = chainβ g := by
    intro K L g
    obtain ⟨m₁, hm₁, h₁⟩ := hAα.2.1 g
    obtain ⟨m₂, hm₂, h₂⟩ := hAβ.2.1 g
    have hmeq : m₁ = m₂ := by
      obtain ⟨t₁, b₁, n₁⟩ := m₁
      obtain ⟨t₂, b₂, n₂⟩ := m₂
      obtain ⟨ht₁, hb₁⟩ := hm₁
      obtain ⟨ht₂, hb₂⟩ := hm₂
      have ht : t₁ = t₂ := ht₁.trans ht₂.symm
      subst ht
      congr 1
      funext U
      exact eq_of_heq ((hb₁ U).trans (hb₂ U).symm)
    exact eq_of_heq (h₁.trans ((heq_of_eq hmeq).trans h₂.symm))
  have h31 : (mapsγ fγ).IsIsomorphic (mapsα fγ) := by
    obtain ⟨P, α0, ψ0, hαiso, hfac⟩ := hρ fγ
    obtain ⟨inv, hcomp₁, hcomp₂⟩ := hAγ.2.2.2.2.2.2.1 α0 hαiso
    have r₁ : (mapsγ fγ).IsIsomorphic (PicardStackMorphism.comp inv (chainγ ψ0)) :=
      hAγ.2.2.2.2.2.2.2 α0 ψ0 fγ hαiso hfac inv hcomp₂ hcomp₁
    have r₂ : (mapsα fγ).IsIsomorphic (PicardStackMorphism.comp inv (chainα ψ0)) :=
      hAα.2.2.2.2.2.2.2 α0 ψ0 fγ hαiso hfac inv
        (by
          show (PicardStackMorphism.comp inv (chainα α0)).IsIsomorphic PicardStackMorphism.id
          rw [← chain_eq_γα α0]
          exact hcomp₂)
        (by
          show (PicardStackMorphism.comp (chainα α0) inv).IsIsomorphic PicardStackMorphism.id
          rw [← chain_eq_γα α0]
          exact hcomp₁)
    rw [chain_eq_γα ψ0] at r₁
    exact r₁.trans r₂.symm
  have h12 : (mapsα fβ).IsIsomorphic (mapsβ fβ) := by
    obtain ⟨P, α0, ψ0, hαiso, hfac⟩ := hρ fβ
    obtain ⟨inv, hcomp₁, hcomp₂⟩ := hAα.2.2.2.2.2.2.1 α0 hαiso
    have r₁ : (mapsα fβ).IsIsomorphic (PicardStackMorphism.comp inv (chainα ψ0)) :=
      hAα.2.2.2.2.2.2.2 α0 ψ0 fβ hαiso hfac inv hcomp₂ hcomp₁
    have r₂ : (mapsβ fβ).IsIsomorphic (PicardStackMorphism.comp inv (chainβ ψ0)) :=
      hAβ.2.2.2.2.2.2.2 α0 ψ0 fβ hαiso hfac inv
        (by
          show (PicardStackMorphism.comp inv (chainβ α0)).IsIsomorphic PicardStackMorphism.id
          rw [← chain_eq_αβ α0]
          exact hcomp₂)
        (by
          show (PicardStackMorphism.comp (chainβ α0) inv).IsIsomorphic PicardStackMorphism.id
          rw [← chain_eq_αβ α0]
          exact hcomp₁)
    rw [chain_eq_αβ ψ0] at r₁
    exact r₁.trans r₂.symm
  have hfinal : (mapsγ fγ).IsIsomorphic ((mapsα fα).comp (mapsβ fβ)) := by
    have hcomp : (mapsα (fα ≫ fβ)).IsIsomorphic ((mapsα fα).comp (mapsα fβ)) :=
      hAα.2.2.2.2.1 fα fβ
    have hcomp' : ((mapsα fα).comp (mapsα fβ)).IsIsomorphic
        ((mapsα fα).comp (mapsβ fβ)) :=
      PicardStackMorphism.IsIsomorphic.comp
        (PicardStackMorphism.IsIsomorphic.refl (mapsα fα)) h12
    refine h31.trans ?_
    rw [hf]
    exact hcomp.trans hcomp'
  obtain ⟨e, hi, -⟩ := hfinal
  have hL := ddpm_dmStackDualPicard_eq_diagram (F := F) (hF := hF) (hStk := hStk)
    (site := site) (hX := hX) (v := v) (L := L)
  have hE := ddpm_dmStackDualPicard_eq_diagram (F := F) (hF := hF) (hStk := hStk)
    (site := site) (hX := hX) (v := v) (L := E)
  have hD := ddpm_dmStackDualPicard_eq_diagram (F := F) (hF := hF) (hStk := hStk)
    (site := site) (hX := hX) (v := v) (L := D)
  have hhcomp : HEq (α ≫ β)
      ((mapsα fα).comp (mapsβ fβ)).toStrongTrans :=
    strongTrans_heq_comp hL hE hD hhα' hhβ'
  exact strongTrans_iso_transport hL hD hhγ' e hi hhcomp

end HodgeAtoms.Stack
