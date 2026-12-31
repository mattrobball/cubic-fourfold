module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
Abstract coherence for the transition compatibility of the pointwise identifications of
pulled-back tautological lines. All schemes, maps, sheaves and base-change isomorphisms are
variables, so the proof is pure algebra in the pullback pseudofunctor of finite locally free
sheaves.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "pbF" => FiniteLocallyFreeSheaf.pullback
local notation "pcF" => FiniteLocallyFreeSheaf.pullbackComp

/-- The pullback congruence of finite locally free sheaves is the transport along the equality
of pullbacks. -/
theorem finiteLocallyFreePullbackCongr_eq_eqToIso {T' T : Scheme.{u}} {f g : T' ⟶ T}
    (h : f = g) (E : FiniteLocallyFreeSheaf T) :
    finiteLocallyFreePullbackCongr h E =
      eqToIso (congrArg (fun k => (pbF k).obj E) h) := by
  subst h
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp [finiteLocallyFreePullbackCongr, Scheme.Modules.pullbackCongr]

/-- Pullback along equal maps commutes with the transport between them. -/
theorem flfPullback_map_eqToHom {T' T : Scheme.{u}} {a b : T' ⟶ T} (p : a = b)
    {E F : FiniteLocallyFreeSheaf T} (φ : E ⟶ F) :
    (pbF a).map φ ≫ eqToHom (congrArg (fun k => (pbF k).obj F) p) =
      eqToHom (congrArg (fun k => (pbF k).obj E) p) ≫ (pbF b).map φ := by
  subst p
  simp

/-- The inverse composition comparison is compatible with replacing the first map by an equal
one. -/
theorem flfPullbackComp_inv_eqToHom_left {X Y Z : Scheme.{u}} {a b : X ⟶ Y} (p : a = b)
    (f : Y ⟶ Z) (M : FiniteLocallyFreeSheaf Z) :
    (pcF a f).inv.app M ≫ eqToHom (congrArg (fun k => (pbF k).obj ((pbF f).obj M)) p) =
      eqToHom (congrArg (fun k => (pbF (k ≫ f)).obj M) p) ≫ (pcF b f).inv.app M := by
  subst p
  simp

/-- The inverse composition comparison is compatible with replacing the second map by an equal
one. -/
theorem flfPullbackComp_inv_eqToHom_right {X Y Z : Scheme.{u}} (f : X ⟶ Y) {a b : Y ⟶ Z}
    (p : a = b) (M : FiniteLocallyFreeSheaf Z) :
    (pcF f a).inv.app M ≫ (pbF f).map (eqToHom (congrArg (fun k => (pbF k).obj M) p)) =
      eqToHom (congrArg (fun k => (pbF (f ≫ k)).obj M) p) ≫ (pcF f b).inv.app M := by
  subst p
  simp

/-- Associativity of the inverse composition comparisons of finite locally free pullback. -/
theorem flfPullbackComp_inv_inv {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (M : FiniteLocallyFreeSheaf W) :
    (pcF (f ≫ g) h).inv.app M ≫ (pcF f g).inv.app ((pbF h).obj M) =
      eqToHom (congrArg (fun k => (pbF k).obj M) (Category.assoc f g h)) ≫
        (pcF f (g ≫ h)).inv.app M ≫ (pbF f).map ((pcF g h).inv.app M) := by
  apply ObjectProperty.hom_ext
  have hM := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
    f g h M.obj
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    Functor.map_comp, eqToHom_map, Category.assoc]
  rw [NatTrans.congr (Scheme.Modules.pullbackComp f g).inv
    (FiniteLocallyFreeSheaf.pullback_obj_obj h M)]
  simp only [Functor.comp_map, eqToHom_map, Category.assoc]
  dsimp only [Functor.comp_obj] at hM ⊢
  simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% hM]
  simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- Associativity of finite locally free pullback, rearranged to pass from `f^* g^* h^*` to
`(f ≫ g)^* h^*` through `(f ≫ g ≫ h)^*`. -/
theorem flfPullback_map_pullbackComp_inv_hom {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ W) (M : FiniteLocallyFreeSheaf W) :
    (pbF f).map ((pcF g h).inv.app M) ≫ (pcF f g).hom.app ((pbF h).obj M) =
      (pcF f (g ≫ h)).hom.app M ≫
        eqToHom (congrArg (fun k => (pbF k).obj M) (Category.assoc f g h).symm) ≫
        (pcF (f ≫ g) h).inv.app M := by
  have h3 := flfPullbackComp_inv_inv f g h M
  rw [← cancel_epi ((pcF f (g ≫ h)).inv.app M), Iso.inv_hom_id_app_assoc,
    ← cancel_mono ((pcF f g).inv.app ((pbF h).obj M))]
  simp only [Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc, Category.comp_id, h3,
    eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  dsimp only [Functor.comp_obj]
  simp only [Category.comp_id]

/-- The structural part of the coherence: two composites of comparison isomorphisms from
`fb^* (s ≫ u)^* M` to `s'^* u'^* pbMap^* M` agree. -/
theorem flfLineTransStructural {B' B PD PDp PDb PDpp : Scheme.{u}} (fb : B' ⟶ B)
    (s : B ⟶ PDp) (u : PDp ⟶ PD) (s' : B' ⟶ PDpp) (u' : PDpp ⟶ PDb)
    (pbMap : PDb ⟶ PD) (pbMap' : PDpp ⟶ PDp)
    (hP : (s' ≫ u') ≫ pbMap = fb ≫ s ≫ u) (hP' : s' ≫ pbMap' = fb ≫ s)
    (hq : pbMap' ≫ u = u' ≫ pbMap) (M : FiniteLocallyFreeSheaf PD) :
    (pbF fb).map ((pcF s u).inv.app M) ≫ (pcF fb s).hom.app ((pbF u).obj M) ≫
        eqToHom (congrArg (fun k => (pbF k).obj ((pbF u).obj M)) hP'.symm) ≫
        (pcF s' pbMap').inv.app ((pbF u).obj M) ≫
        (pbF s').map ((pcF pbMap' u).hom.app M) ≫
        (pbF s').map (eqToHom (congrArg (fun k => (pbF k).obj M) hq)) ≫
        (pbF s').map ((pcF u' pbMap).inv.app M) =
      (pcF fb (s ≫ u)).hom.app M ≫
        eqToHom (congrArg (fun k => (pbF k).obj M) hP.symm) ≫
        (pcF (s' ≫ u') pbMap).inv.app M ≫ (pcF s' u').inv.app ((pbF pbMap).obj M) := by
  rw [reassoc_of% (flfPullback_map_pullbackComp_inv_hom fb s u M),
    reassoc_of% (flfPullbackComp_inv_eqToHom_left hP'.symm u M),
    reassoc_of% (flfPullbackComp_inv_inv s' pbMap' u M),
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% (flfPullbackComp_inv_eqToHom_right s' hq M),
    flfPullbackComp_inv_inv s' u' pbMap M]
  simp only [eqToHom_trans_assoc]

/-- Transition compatibility of the pointwise identifications of pulled-back tautological lines,
over abstract schemes, maps, finite locally free sheaves and base-change isomorphisms. Here
`t = s ≫ u` and `t' = s' ≫ u'` are the sections, `pbMap` and `pbMap'` the transition maps of the
projective bundles, `l1, l1'` the identifications at the two points, `l2, l2'` the transitions,
and `L12L, L12R` the base-change isomorphisms along the two composites, related by the
composition laws `hcomp1, hcomp2` and the congruence `hcongr`. -/
theorem flfLineTransCoherence {B' B PD PDp PDb PDpp : Scheme.{u}} (fb : B' ⟶ B)
    (t : B ⟶ PD) (s : B ⟶ PDp) (u : PDp ⟶ PD) (hs : t = s ≫ u)
    (t' : B' ⟶ PDb) (s' : B' ⟶ PDpp) (u' : PDpp ⟶ PDb) (hs' : t' = s' ≫ u')
    (pbMap : PDb ⟶ PD) (pbMap' : PDpp ⟶ PDp)
    (hP : t' ≫ pbMap = fb ≫ t) (hP' : s' ≫ pbMap' = fb ≫ s)
    (XL XR : PDpp ⟶ PD) (hf1 : pbMap' ≫ u = XL) (hf2 : u' ≫ pbMap = XR) (hf12 : XL = XR)
    (M : FiniteLocallyFreeSheaf PD) (Mp : FiniteLocallyFreeSheaf PDp)
    (Mb : FiniteLocallyFreeSheaf PDb) (Mpp : FiniteLocallyFreeSheaf PDpp)
    (l1 : (pbF u).obj M ≅ Mp) (l2 : (pbF pbMap').obj Mp ≅ Mpp)
    (l2' : (pbF pbMap).obj M ≅ Mb) (l1' : (pbF u').obj Mb ≅ Mpp)
    (L12L : (pbF XL).obj M ≅ Mpp) (L12R : (pbF XR).obj M ≅ Mpp)
    (hcomp1 : finiteLocallyFreePullbackCongr hf1.symm M ≪≫ (pcF pbMap' u).symm.app M ≪≫
      (pbF pbMap').mapIso l1 ≪≫ l2 = L12L)
    (hcomp2 : finiteLocallyFreePullbackCongr hf2.symm M ≪≫ (pcF u' pbMap).symm.app M ≪≫
      (pbF u').mapIso l2' ≪≫ l1' = L12R)
    (hcongr : finiteLocallyFreePullbackCongr hf12.symm M ≪≫ L12L = L12R) :
    (pbF fb).mapIso (finiteLocallyFreePullbackCongr hs M ≪≫ (pcF s u).symm.app M ≪≫
        (pbF s).mapIso l1) ≪≫
      ((pcF fb s).app Mp ≪≫ finiteLocallyFreePullbackCongr hP'.symm Mp ≪≫
        (pcF s' pbMap').symm.app Mp ≪≫ (pbF s').mapIso l2) =
    ((pcF fb t).app M ≪≫ finiteLocallyFreePullbackCongr hP.symm M ≪≫
        (pcF t' pbMap).symm.app M ≪≫ (pbF t').mapIso l2') ≪≫
      (finiteLocallyFreePullbackCongr hs' Mb ≪≫ (pcF s' u').symm.app Mb ≪≫
        (pbF s').mapIso l1') := by
  subst hs hs' hf1 hf2
  simp only [finiteLocallyFreePullbackCongr_eq_eqToIso] at hcomp1 hcomp2 hcongr ⊢
  have hq : pbMap' ≫ u = u' ≫ pbMap := hf12
  -- the composition and congruence laws combine to one relation between `l1, l2` and `l2', l1'`
  have hl : (pbF pbMap').map l1.hom ≫ l2.hom =
      (pcF pbMap' u).hom.app M ≫ eqToHom (congrArg (fun k => (pbF k).obj M) hq) ≫
        (pcF u' pbMap).inv.app M ≫ (pbF u').map l2'.hom ≫ l1'.hom := by
    have h1 := congrArg Iso.hom hcomp1
    have h2 := congrArg Iso.hom hcomp2
    have h3 := congrArg Iso.hom hcongr
    simp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp, Iso.symm_hom,
      Iso.app_inv, Iso.app_hom, Functor.mapIso_hom] at h1 h2 h3
    rw [← cancel_epi ((pcF pbMap' u).inv.app M), Iso.inv_hom_id_app_assoc, h1, h2, ← h3]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp, Iso.symm_hom,
    Iso.app_inv, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    CategoryTheory.Functor.map_id]
  have n1 : (pbF fb).map ((pbF s).map l1.hom) ≫ (pcF fb s).hom.app Mp =
      (pcF fb s).hom.app ((pbF u).obj M) ≫ (pbF (fb ≫ s)).map l1.hom :=
    (pcF fb s).hom.naturality l1.hom
  have n2 := flfPullback_map_eqToHom hP'.symm l1.hom
  have n3 : (pbF (s' ≫ pbMap')).map l1.hom ≫ (pcF s' pbMap').inv.app Mp =
      (pcF s' pbMap').inv.app ((pbF u).obj M) ≫ (pbF s').map ((pbF pbMap').map l1.hom) :=
    (pcF s' pbMap').inv.naturality l1.hom
  have n4 : (pbF (s' ≫ u')).map l2'.hom ≫ (pcF s' u').inv.app Mb =
      (pcF s' u').inv.app ((pbF pbMap).obj M) ≫ (pbF s').map ((pbF u').map l2'.hom) :=
    (pcF s' u').inv.naturality l2'.hom
  have hS := flfLineTransStructural fb s u s' u' pbMap pbMap' hP hP' hq M
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% n3, ← Functor.map_comp, hl, reassoc_of% n4]
  simp only [Functor.map_comp, Category.assoc] at hS ⊢
  rw [← reassoc_of% hS]

end HodgeAtoms.Stack
