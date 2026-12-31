module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf2.site_base_change
public import StacksFrontier.AlgebraicGeometry.Quot.DerivedPullbackPseudofunctor
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.FinitePresentationModuleAffineSystem
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import StacksFrontier.AlgebraicGeometry.Quot.ZarConeRelHomSheaf
import StacksFrontier.AlgebraicGeometry.Quot.RelativeHomPullbackDataBridge
import StacksFrontier.AlgebraicGeometry.Spaces.ConormalSquareTransportAgreement
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAssociatedModulePullbackNaturality

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

universe u

noncomputable section

/-- A diagram chase: if the composite comparisons `iF`, `iG` factor through the images under
`P` of `aF`, `aG`, the comparisons `bF`, `bG` and the images under `R` of `pF`, `pG`, and `b` is
natural, then conjugating along `R` of `pF`, `pG` and `iF`, `iG` is conjugating along `P` of
`aF`, `aG` and the isomorphisms `cF`, `cG`. -/
private theorem conj_of_squares {K K' J : Type*} [Category K] [Category K'] [Category J]
    {UF UG WF WG : K'} {ZF ZG : K} {jF jG mF mG : J}
    (P : K' ⥤ K) (R : J ⥤ K) (cF : P.obj UF ≅ ZF) (cG : P.obj UG ≅ ZG)
    (aF : UF ≅ WF) (aG : UG ≅ WG)
    (bF : P.obj WF ≅ R.obj jF) (bG : P.obj WG ≅ R.obj jG)
    (pF : jF ≅ mF) (pG : jG ≅ mG)
    (iF : ZF ≅ R.obj mF) (iG : ZG ≅ R.obj mG)
    (r : WF ⟶ WG) (s : jF ⟶ jG)
    (hF : P.map aF.hom ≫ bF.hom ≫ R.map pF.hom = cF.hom ≫ iF.hom)
    (hG : P.map aG.hom ≫ bG.hom ≫ R.map pG.hom = cG.hom ≫ iG.hom)
    (hnat : P.map r ≫ bG.hom = bF.hom ≫ R.map s) :
    iF.hom ≫ R.map (pF.inv ≫ s ≫ pG.hom) ≫ iG.inv =
      cF.inv ≫ P.map (aF.hom ≫ r ≫ aG.inv) ≫ cG.hom := by
  have h1 : iF = cF.symm ≪≫ P.mapIso aF ≪≫ bF ≪≫ R.mapIso pF := by
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [hF, Iso.inv_hom_id_assoc]
  have h2 : iG = cG.symm ≪≫ P.mapIso aG ≪≫ bG ≪≫ R.mapIso pG := by
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [hG, Iso.inv_hom_id_assoc]
  have h3 : bF.hom ≫ R.map s ≫ bG.inv = P.map r := by
    rw [← reassoc_of% hnat, Iso.hom_inv_id, Category.comp_id]
  subst h1 h2
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, CategoryTheory.Functor.map_comp, Category.assoc,
    Iso.map_hom_inv_id_assoc]
  rw [reassoc_of% h3]

/-- Restriction of morphisms of pulled-back modules, read on the small étale sites: for
`g ≫ q = p` in the big fppf site and `α : q^*F ⟶ q^*G` on schemes, the comparison of inverse
images carries the pullback of `α` along `g` to the conjugate of the comparison of `α` along
the composition triangle of module inverse images. -/
private theorem representedPullback_conj_restrict (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S)
    {T₁ T₂ T₃ : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (g : T₁ ⟶ T₂) (q : T₂ ⟶ T₃) (p : T₁ ⟶ T₃) (h : g ≫ q = p)
    (h' : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g ≫
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS q =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS p)
    (𝓕 𝓖 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₃).Modules)
    (α : (Scheme.Modules.pullback (B.inclusion.map q.left)).obj 𝓕 ⟶
      (Scheme.Modules.pullback (B.inclusion.map q.left)).obj 𝓖)
    (hgq : B.inclusion.map g.left ≫ B.inclusion.map q.left = B.inclusion.map p.left) :
    (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS p
        (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS p) 𝓕).hom ≫
      (Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS T₁).map
        ((Scheme.Modules.pullbackCongr hgq).inv.app 𝓕 ≫
          (Scheme.Modules.pullbackComp (B.inclusion.map g.left) (B.inclusion.map q.left)).inv.app 𝓕 ≫
          (Scheme.Modules.pullback (B.inclusion.map g.left)).map α ≫
          (Scheme.Modules.pullbackComp (B.inclusion.map g.left) (B.inclusion.map q.left)).hom.app 𝓖 ≫
          (Scheme.Modules.pullbackCongr hgq).hom.app 𝓖) ≫
      (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS p
        (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS p) 𝓖).inv =
    Stacks.CategoryTheory.Functor.conjHom
      (Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS h')
      ((Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS q
          (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS q) 𝓕).hom ≫
        (Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS T₂).map α ≫
        (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS q
          (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS q) 𝓖).inv) := by
  subst h
  have hβ : (Scheme.Modules.pullbackCongr hgq).inv.app 𝓕 ≫
          (Scheme.Modules.pullbackComp (B.inclusion.map g.left) (B.inclusion.map q.left)).inv.app 𝓕 ≫
          (Scheme.Modules.pullback (B.inclusion.map g.left)).map α ≫
          (Scheme.Modules.pullbackComp (B.inclusion.map g.left) (B.inclusion.map q.left)).hom.app 𝓖 ≫
          (Scheme.Modules.pullbackCongr hgq).hom.app 𝓖 =
      (Scheme.Modules.pullbackComp (B.inclusion.map g.left) (B.inclusion.map q.left)).inv.app 𝓕 ≫
          (Scheme.Modules.pullback (B.inclusion.map g.left)).map α ≫
          (Scheme.Modules.pullbackComp (B.inclusion.map g.left) (B.inclusion.map q.left)).hom.app 𝓖 := by
    have hc1 : (Scheme.Modules.pullbackCongr hgq).inv.app 𝓕 = 𝟙 _ := rfl
    have hc2 : (Scheme.Modules.pullbackCongr hgq).hom.app 𝓖 = 𝟙 _ := rfl
    rw [hc1, hc2]
    erw [Category.id_comp, Category.comp_id]
  have htri : Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B S hS h' =
      (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)
        (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS q)).symm :=
    Stacks.AlgebraicGeometry.Space.modulePullbackTriangle_rfl _ _
  rw [hβ, htri]
  have hnat := Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso_naturality
    B S hS g (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS g) α
  have hF := Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso_comp_of_eq
    B S hS g q (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS g)
    (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS q)
    (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS (g ≫ q)) 𝓕 _ rfl
  have hG := Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso_comp_of_eq
    B S hS g q (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS g)
    (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS q)
    (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS (g ≫ q)) 𝓖 _ rfl
  exact conj_of_squares
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
    (Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS T₁)
    ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS q)).app _)
    ((Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS q)).app _)
    (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS q
      (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS q) 𝓕)
    (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS q
      (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS q) 𝓖)
    (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS g
      (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS g) _)
    (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS g
      (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS g) _)
    ((Scheme.Modules.pullbackComp (B.inclusion.map g.left) (B.inclusion.map q.left)).app 𝓕)
    ((Scheme.Modules.pullbackComp (B.inclusion.map g.left) (B.inclusion.map q.left)).app 𝓖)
    (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS (g ≫ q)
      (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS (g ≫ q)) 𝓕)
    (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS (g ≫ q)
      (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS (g ≫ q)) 𝓖)
    _ _ hF hG hnat

/-- The comparison of the isomorphisms of inverse images of modules with the pullback along a
morphism of schemes, at one morphism of the site. -/
private def siteHomEquiv (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (p : T' ⟶ T)
    (𝓕 𝓖 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Modules)
    (h𝓕 : 𝓕.IsQuasicoherent) (h𝓖 : 𝓖.IsQuasicoherent) :
    ((Scheme.Modules.pullback (B.inclusion.map p.left)).obj 𝓕 ⟶
      (Scheme.Modules.pullback (B.inclusion.map p.left)).obj 𝓖) ≃
    (((Stacks.AlgebraicGeometry.Space.modulePullbackData B S hS).pull
          (Stacks.AlgebraicGeometry.schemeSpaceMap p)).obj
        ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS T).obj 𝓕) ⟶
      ((Stacks.AlgebraicGeometry.Space.modulePullbackData B S hS).pull
          (Stacks.AlgebraicGeometry.schemeSpaceMap p)).obj
        ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS T).obj 𝓖)) :=
  have h1 : ((Scheme.Modules.pullback (B.inclusion.map p.left)).obj 𝓕).IsQuasicoherent := by
    infer_instance
  have h2 : ((Scheme.Modules.pullback (B.inclusion.map p.left)).obj 𝓖).IsQuasicoherent := by
    infer_instance
  (Equiv.ofBijective
      (fun a : (Scheme.Modules.pullback (B.inclusion.map p.left)).obj 𝓕 ⟶
          (Scheme.Modules.pullback (B.inclusion.map p.left)).obj 𝓖 =>
        (Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS T').map a)
      ⟨fun _ _ hab => Stacks.AlgebraicGeometry.Space.representedZariskiToEtale_map_injective
          B S hS T' h1 h2 hab,
        fun φ => Stacks.AlgebraicGeometry.Space.representedZariskiToEtale_map_surjective
          B S hS T' h1 h2 φ⟩).trans
    (Iso.homCongr
      (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS p
        (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS p) 𝓕).symm
      (Stacks.AlgebraicGeometry.Space.representedAssociatedModulePullbackIso B S hS p
        (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map B S hS p) 𝓖).symm)

/-- The comparison `siteHomEquiv` carries restriction of morphisms of pulled-back modules to
restriction in the relative Hom functor. -/
private theorem siteHomEquiv_pullHom (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S)
    {T₁ T₂ T₃ : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (g : T₁ ⟶ T₂) (q : T₂ ⟶ T₃) (p : T₁ ⟶ T₃) (h : g ≫ q = p)
    (h' : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g ≫
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS q =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS p)
    (𝓕 𝓖 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₃).Modules)
    (h𝓕 : 𝓕.IsQuasicoherent) (h𝓖 : 𝓖.IsQuasicoherent)
    (α : (Scheme.Modules.pullback (B.inclusion.map q.left)).obj 𝓕 ⟶
      (Scheme.Modules.pullback (B.inclusion.map q.left)).obj 𝓖)
    (hgq : B.inclusion.map g.left ≫ B.inclusion.map q.left = B.inclusion.map p.left) :
    siteHomEquiv B S hS p 𝓕 𝓖 h𝓕 h𝓖 (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor) α (B.inclusion.map g.left)
          (B.inclusion.map p.left) (B.inclusion.map p.left) hgq hgq) =
      Stacks.CategoryTheory.Functor.conjHom
        ((Stacks.AlgebraicGeometry.Space.modulePullbackData B S hS).triangle h')
        (siteHomEquiv B S hS q 𝓕 𝓖 h𝓕 h𝓖 α) := by
  rw [Stacks.AlgebraicGeometry.Space.modulePullbackData_triangle]
  have e := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom α
    (B.inclusion.map g.left) (B.inclusion.map p.left) (B.inclusion.map p.left) hgq hgq
  exact (congrArg (siteHomEquiv B S hS p 𝓕 𝓖 h𝓕 h𝓖) e).trans
    (representedPullback_conj_restrict B S hS g q p h h' 𝓕 𝓖 α hgq)

/-- The presheaf of morphisms of the two pulled-back sheaves, on the objects of the site. -/
abbrev siteSchemeHom (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (π : C ⟶ S) (L M : C.Modules) :
    (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type (u + 1) :=
  ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).op ⋙
    ((Over.pullback π).op ⋙
      TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom L M)) ⋙
    uliftFunctor.{u + 1, u}

/-- Restriction in the presheaf of morphisms of pulled-back modules, spelled with the
morphisms of schemes underlying the morphisms of the site. -/
private theorem siteSchemeHom_map (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S C : Scheme.{u}) (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S) (L M : C.Modules)
    {t t' : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ} (f : t ⟶ t')
    (x : (siteSchemeHom B S C hS π L M).obj t)
    (y : (Scheme.Modules.pullback (B.inclusion.map (siteFiberSnd B S C hS hC π t.unop).left)).obj L ⟶
      (Scheme.Modules.pullback (B.inclusion.map (siteFiberSnd B S C hS hC π t.unop).left)).obj M)
    (hy : x = ULift.up y)
    (hgq : B.inclusion.map ((siteFiberFunctor B S C hS hC π).map f.unop).left ≫
        B.inclusion.map (siteFiberSnd B S C hS hC π t.unop).left =
      B.inclusion.map (siteFiberSnd B S C hS hC π t'.unop).left) :
    (siteSchemeHom B S C hS π L M).map f x = ULift.up
      (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor) y
        (B.inclusion.map ((siteFiberFunctor B S C hS hC π).map f.unop).left)
        (B.inclusion.map (siteFiberSnd B S C hS hC π t'.unop).left)
        (B.inclusion.map (siteFiberSnd B S C hS hC π t'.unop).left) hgq hgq) := by
  subst hy
  rfl

/-- The comparison `siteHomEquiv` commutes with restriction. -/
private theorem siteHomEquiv_siteSchemeHom_map (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S C : Scheme.{u}) (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S) (L M : C.Modules)
    (hL : L.IsQuasicoherent) (hM : M.IsQuasicoherent)
    {t t' : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ} (f : t ⟶ t')
    (x : (siteSchemeHom B S C hS π L M).obj t) :
    siteHomEquiv B S hS (siteFiberSnd B S C hS hC π t'.unop) L M hL hM
        (ULift.down ((siteSchemeHom B S C hS π L M).map f x)) =
      Stacks.CategoryTheory.Functor.conjHom
        ((Stacks.AlgebraicGeometry.Space.modulePullbackData B S hS).triangle
          ((siteFiberCone B S C hS hC π).w f.unop))
        (siteHomEquiv B S hS (siteFiberSnd B S C hS hC π t.unop) L M hL hM (ULift.down x)) := by
  have hgq : B.inclusion.map ((siteFiberFunctor B S C hS hC π).map f.unop).left ≫
      B.inclusion.map (siteFiberSnd B S C hS hC π t.unop).left =
      B.inclusion.map (siteFiberSnd B S C hS hC π t'.unop).left :=
    congrArg (fun k : siteFiber B S C hS hC π t'.unop ⟶ siteC B S C hS hC π =>
      B.inclusion.map k.left) (siteFiberFunctor_map_snd B S C hS hC π f.unop)
  refine (congrArg (fun z => siteHomEquiv B S hS (siteFiberSnd B S C hS hC π t'.unop) L M hL hM
    (ULift.down z))
    (siteSchemeHom_map B S C hS hC π L M f x (ULift.down x) rfl hgq)).trans ?_
  dsimp only
  exact siteHomEquiv_pullHom B S hS
    (T₁ := siteFiber B S C hS hC π t'.unop) (T₂ := siteFiber B S C hS hC π t.unop)
    ((siteFiberFunctor B S C hS hC π).map f.unop) (siteFiberSnd B S C hS hC π t.unop)
    (siteFiberSnd B S C hS hC π t'.unop) (siteFiberFunctor_map_snd B S C hS hC π f.unop)
    ((siteFiberCone B S C hS hC π).w f.unop) L M hL hM (ULift.down x) hgq

/-- A family of equivalences onto the homomorphisms of inverse images along a cone, carrying
restriction to conjugation, is an isomorphism with the relative Hom functor of the cone. -/
private theorem nonempty_iso_relHomFunctor {A : Type*} [Category* A] {D : A → Type*}
    [∀ a, Category* (D a)] (P : Stacks.CategoryTheory.PullbackData A D) (hP : P.IsCoherent)
    {I : Type*} [Category* I] {π : I ⥤ A} {a₀ : A}
    (κ : Stacks.CategoryTheory.PullbackData.ConeTo π a₀) (M N : D a₀)
    {F : Iᵒᵖ ⥤ Type _}
    (e : ∀ t : Iᵒᵖ, F.obj t ≃
      ((P.pull (κ.leg t.unop)).obj M ⟶ (P.pull (κ.leg t.unop)).obj N))
    (he : ∀ {t t' : Iᵒᵖ} (f : t ⟶ t') (x : F.obj t),
      e t' (F.map f x) = Stacks.CategoryTheory.Functor.conjHom (P.triangle (κ.w f.unop)) (e t x)) :
    Nonempty (F ≅ P.relHomFunctor hP κ M N) :=
  ⟨NatIso.ofComponents (fun t => Equiv.toIso (e t))
    (fun f => ConcreteCategory.hom_ext _ _ (fun x => he f x))⟩

/-- Over the big fppf site of `S`, the presheaf of morphisms of the two pulled-back
quasi-coherent sheaves is the relative Hom functor of the corresponding modules on the small
étale sites, along the projections `t ×_S C ⟶ C`. -/
theorem nonempty_siteHom_iso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S C : Scheme.{u}) (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S) (L M : C.Modules)
    (hL : L.IsQuasicoherent) (hM : M.IsQuasicoherent) :
    Nonempty (siteSchemeHom B S C hS π L M ≅
      (Stacks.AlgebraicGeometry.Space.modulePullbackData B S hS).relHomFunctor
        (Stacks.AlgebraicGeometry.Space.modulePullbackData_isCoherent B S hS)
        (siteFiberCone B S C hS hC π)
        ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
          (siteC B S C hS hC π)).obj L)
        ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
          (siteC B S C hS hC π)).obj M)) :=
  nonempty_iso_relHomFunctor _ _ _ _ _
    (fun t => Equiv.ulift.trans
      (siteHomEquiv B S hS (siteFiberSnd B S C hS hC π t.unop) L M hL hM))
    (fun f x => siteHomEquiv_siteSchemeHom_map B S C hS hC π L M hL hM f x)

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
