module

public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionsBaseChange
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.TautologicalDatumBaseChangeSpec
import StacksFrontier.AlgebraicGeometry.GroupScheme.QuasicoherentPullbackFunctor

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Transport along an equality of scheme maps commutes with pullback of a morphism of finite
locally free sheaves. -/
private theorem flfPullbackEqToHom_naturality {X Z : Scheme.{u}} {k k' : X ⟶ Z} (h : k = k')
    {A B : FiniteLocallyFreeSheaf Z} (m : A ⟶ B) :
    eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj A) h) ≫
        (FiniteLocallyFreeSheaf.pullback k').map m =
      (FiniteLocallyFreeSheaf.pullback k).map m ≫
        eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj B) h) := by
  subst h
  simp

/-- The section-square coherence of `Stacks.Modules.sectionSquare_coherence`, for finite locally
free sheaves. -/
private theorem flfSectionSquare_coherence {T T' P P' : Scheme.{u}} (g : T' ⟶ T) (π : P ⟶ T)
    (π' : P' ⟶ T') (b : P' ⟶ P) (σ : T ⟶ P) (σ' : T' ⟶ P')
    (hσ : σ ≫ π = 𝟙 T) (hσ' : σ' ≫ π' = 𝟙 T') (hb : b ≫ π = π' ≫ g) (hbc : σ' ≫ b = g ≫ σ)
    (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullbackComp g σ).hom.app ((FiniteLocallyFreeSheaf.pullback π).obj E) ≫
        eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj
          ((FiniteLocallyFreeSheaf.pullback π).obj E)) hbc.symm) ≫
        (FiniteLocallyFreeSheaf.pullbackComp σ' b).inv.app ((FiniteLocallyFreeSheaf.pullback π).obj E) ≫
        (FiniteLocallyFreeSheaf.pullback σ').map ((FiniteLocallyFreeSheaf.pullbackComp b π).hom.app E) ≫
        (FiniteLocallyFreeSheaf.pullback σ').map
          (eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hb)) ≫
        (FiniteLocallyFreeSheaf.pullback σ').map ((FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app E) ≫
        (FiniteLocallyFreeSheaf.pullbackComp σ' π').hom.app ((FiniteLocallyFreeSheaf.pullback g).obj E) ≫
        eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj
          ((FiniteLocallyFreeSheaf.pullback g).obj E)) hσ') ≫
        (FiniteLocallyFreeSheaf.pullbackId T').hom.app ((FiniteLocallyFreeSheaf.pullback g).obj E) =
      (FiniteLocallyFreeSheaf.pullback g).map ((FiniteLocallyFreeSheaf.pullbackComp σ π).hom.app E) ≫
        (FiniteLocallyFreeSheaf.pullback g).map
          (eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hσ)) ≫
        (FiniteLocallyFreeSheaf.pullback g).map ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E) := by
  have h := Stacks.Modules.sectionSquare_coherence g σ π σ' π' b hσ hσ' hb hbc E.obj
  rw [← Stacks.Modules.pullbackCongr_symm_hom hbc] at h
  simp only [Stacks.Modules.pullbackCongr_hom_app, eqToHom_map] at h
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, ObjectProperty.eqToHom_hom,
    Functor.map_comp, eqToHom_map, Category.assoc]
  rw [NatTrans.congr (Scheme.Modules.pullbackComp g σ).hom
      (FiniteLocallyFreeSheaf.pullback_obj_obj π E),
    NatTrans.congr (Scheme.Modules.pullbackComp σ' b).inv
      (FiniteLocallyFreeSheaf.pullback_obj_obj π E),
    NatTrans.congr (Scheme.Modules.pullbackComp σ' π').hom
      (FiniteLocallyFreeSheaf.pullback_obj_obj g E),
    NatTrans.congr (Scheme.Modules.pullbackId T').hom
      (FiniteLocallyFreeSheaf.pullback_obj_obj g E)]
  simp only [Functor.comp_map, Functor.id_map, eqToHom_map, Category.assoc]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  dsimp only [Functor.comp_obj, Functor.id_obj] at h
  rw [reassoc_of% h]

/-- Base change of the native tautological inclusion, for abstract data: given sections `σ`,
`σ'` of `π`, `π'` compatible with a map `b` over `g`, a square of inclusions `i`, `i'` over `b`
and `e`, the induced maps `n`, `n'` (pullback of the inclusion along the section followed by the
section identification) commute with the transition `t` and `e`. -/
theorem nativeInclBaseChangeSquare {T T' P P' : Scheme.{u}} (g : T' ⟶ T) (π : P ⟶ T)
    (π' : P' ⟶ T') (b : P' ⟶ P) (σ : T ⟶ P) (σ' : T' ⟶ P')
    (hσ : σ ≫ π = 𝟙 T) (hσ' : σ' ≫ π' = 𝟙 T') (hb : b ≫ π = π' ≫ g) (hbc : σ' ≫ b = g ≫ σ)
    {E : FiniteLocallyFreeSheaf T} {E' : FiniteLocallyFreeSheaf T'}
    (e : (FiniteLocallyFreeSheaf.pullback g).obj E ⟶ E')
    {L : FiniteLocallyFreeSheaf P} {L' : FiniteLocallyFreeSheaf P'}
    (i : L ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    (i' : L' ⟶ (FiniteLocallyFreeSheaf.pullback π').obj E')
    (lam : (FiniteLocallyFreeSheaf.pullback b).obj L ⟶ L')
    (hsquare : lam ≫ i' =
      (FiniteLocallyFreeSheaf.pullback b).map i ≫
        (FiniteLocallyFreeSheaf.pullbackComp b π).hom.app E ≫
        eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hb) ≫
        (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback π').map e)
    (c₁ : (FiniteLocallyFreeSheaf.pullback (σ ≫ π)).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)
    (hc₁ : c₁ = eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hσ))
    (c₂ : (FiniteLocallyFreeSheaf.pullback (σ' ≫ π')).obj E' ⟶
      (FiniteLocallyFreeSheaf.pullback (𝟙 T')).obj E')
    (hc₂ : c₂ = eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E') hσ'))
    (c₃ : (FiniteLocallyFreeSheaf.pullback (g ≫ σ)).obj L ⟶
      (FiniteLocallyFreeSheaf.pullback (σ' ≫ b)).obj L)
    (hc₃ : c₃ = eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj L) hbc.symm))
    (n : (FiniteLocallyFreeSheaf.pullback σ).obj L ⟶ E)
    (hn : n = (FiniteLocallyFreeSheaf.pullback σ).map i ≫
      (FiniteLocallyFreeSheaf.pullbackComp σ π).hom.app E ≫ c₁ ≫
      (FiniteLocallyFreeSheaf.pullbackId T).hom.app E)
    (n' : (FiniteLocallyFreeSheaf.pullback σ').obj L' ⟶ E')
    (hn' : n' = (FiniteLocallyFreeSheaf.pullback σ').map i' ≫
      (FiniteLocallyFreeSheaf.pullbackComp σ' π').hom.app E' ≫ c₂ ≫
      (FiniteLocallyFreeSheaf.pullbackId T').hom.app E')
    (t : (FiniteLocallyFreeSheaf.pullback g).obj ((FiniteLocallyFreeSheaf.pullback σ).obj L) ⟶
      (FiniteLocallyFreeSheaf.pullback σ').obj L')
    (ht : t = (FiniteLocallyFreeSheaf.pullbackComp g σ).hom.app L ≫ c₃ ≫
      (FiniteLocallyFreeSheaf.pullbackComp σ' b).inv.app L ≫
      (FiniteLocallyFreeSheaf.pullback σ').map lam) :
    t ≫ n' = (FiniteLocallyFreeSheaf.pullback g).map n ≫ e := by
  subst hn hn' ht hc₁ hc₂ hc₃
  have n5 := (FiniteLocallyFreeSheaf.pullbackComp g σ).hom.naturality i
  have n4 := (FiniteLocallyFreeSheaf.pullbackComp σ' b).inv.naturality i
  have n6 := flfPullbackEqToHom_naturality hbc.symm i
  have n1 := (FiniteLocallyFreeSheaf.pullbackComp σ' π').hom.naturality e
  have n2 := flfPullbackEqToHom_naturality hσ' e
  have n3 := (FiniteLocallyFreeSheaf.pullbackId T').hom.naturality e
  simp only [Functor.comp_map, Functor.id_map] at n1 n3 n4 n5
  have coh := flfSectionSquare_coherence g π π' b σ σ' hσ hσ' hb hbc E
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc (FiniteLocallyFreeSheaf.pullback σ') lam i', hsquare]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% n1, ← reassoc_of% n2, n3, ← reassoc_of% n4, reassoc_of% n6,
    ← reassoc_of% n5]
  congr 1
  exact (reassoc_of% coh) e

/-- The native tautological inclusion at a section, written with module maps, is the pullback of
a finite locally free lift of the inclusion followed by the section identifications. -/
theorem nativeIncl_homMk_eq {T P : Scheme.{u}} (π : P ⟶ T) (σ : T ⟶ P) (hσ : σ ≫ π = 𝟙 T)
    (E : FiniteLocallyFreeSheaf T) (L : FiniteLocallyFreeSheaf P)
    (incl : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (i : L ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    (hi : i.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) = incl)
    (c : (FiniteLocallyFreeSheaf.pullback (σ ≫ π)).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)
    (hc : c = eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hσ)) :
    (ObjectProperty.homMk
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ L) ≫
        (Scheme.Modules.pullback σ).map incl ≫
        (Scheme.Modules.pullbackComp σ π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hσ).hom.app E.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E.obj) :
      (FiniteLocallyFreeSheaf.pullback σ).obj L ⟶ E) =
    (FiniteLocallyFreeSheaf.pullback σ).map i ≫
      (FiniteLocallyFreeSheaf.pullbackComp σ π).hom.app E ≫ c ≫
      (FiniteLocallyFreeSheaf.pullbackId T).hom.app E := by
  subst hi hc
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, ObjectProperty.eqToHom_hom,
    Stacks.Modules.pullbackCongr_hom_app, Functor.map_comp, eqToHom_map, Category.assoc]
  simp only [eqToHom_trans_assoc]

end HodgeAtoms.Stack
