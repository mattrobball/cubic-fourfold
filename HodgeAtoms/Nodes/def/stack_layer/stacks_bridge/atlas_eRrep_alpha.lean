module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_liftBased_point_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_eRrep_extraction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import Mathlib.CategoryTheory.FiberedCategory.HomLift

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The atlas point isomorphism: for `a : Over V` over `W`, the `A.map` point of the transported
scheme morphism of `a` is isomorphic to the transport of the fibre of the atlas point functor
at `a`. -/
@[blueprint "atlas_eRrep_alpha"]
  noncomputable def atlasAlphaIso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U) (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hvertid : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
        ψ ha ha (𝟙 W) (𝟙 a) hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber) =
          𝟙 _))
    (hvertcomp : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W) (hc : c.base = W)
          (φ : a ⟶ b) (χ : b ⟶ c)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
          (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
        ψ ha hc (𝟙 W) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber) =
          (ψ ha hb (𝟙 W) φ hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber)) ≫
          (ψ hb hc (𝟙 W) χ hχ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber)))) :
    ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (a : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))) (ha : a.left = W)
      (haPA : ((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙ pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a)).base = W),
      ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.obj
        (ULift.up (Discrete.mk (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom)))) ≅
      ((𝒳.X.toSchPseudofunctor.map
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
          W.left.obj ⟶ ((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙ pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a)).base.left.obj).op.toLoc)).toFunctor.obj
        ((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙ pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a)).fiber) := by
    classical
    set PA : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⥤ ToBigFppfObj B S hS 𝒳 :=
      (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙ pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) with hPAdef
    intro W a ha haPA
    have hPAbaseLeft : (PA.obj a).base.left.obj = a.left.left.obj := by
      have h1 : (PA.obj a).base =
          (Over.map (ObjectProperty.homMk (𝒳.atlasStr A) : B.obj hAU ⟶ B.obj hS)).obj
            ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a) :=
        congrArg (fun x : ToBigFppfObj B S hS 𝒳 => x.base)
          (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) _)
      rw [h1]
      rfl
    set s_aPA : (PA.obj a).base.left.obj ⟶ A.U :=
      eqToHom hPAbaseLeft ≫ a.hom.left.hom with hs_aPA
    have hmapped : ((schemeStack A.U).toSchPseudofunctor.map
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
          W.left.obj ⟶ (PA.obj a).base.left.obj).op.toLoc)).toFunctor.obj
        (ULift.up (Discrete.mk s_aPA)) =
        ULift.up (Discrete.mk (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom)) := by
      apply ULift.ext
      refine congrArg Discrete.mk ?_
      show ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
          W.left.obj ⟶ (PA.obj a).base.left.obj) ≫ s_aPA) = _
      rw [hs_aPA, ← Category.assoc, eqToHom_trans]
      exact congrArg (fun g => g ≫ a.hom.left.hom) (congrArg eqToHom (proof_irrel _ _))
    have hmapped2 : ((schemeStack A.U).toSchPseudofunctor.map
        ((eqToHom hPAbaseLeft).op.toLoc)).toFunctor.obj
        (ULift.up (Discrete.mk a.hom.left.hom)) =
        ULift.up (Discrete.mk s_aPA) := by
      apply ULift.ext
      exact congrArg Discrete.mk rfl
    set eIso : (PA.obj a) ≅ _ :=
      eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a)) with heIsoDef
    have hb'E : (Over.map (ObjectProperty.homMk (𝒳.atlasStr A) : B.obj hAU ⟶ B.obj hS)).obj
          ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a) = (PA.obj a).base :=
      (congrArg (fun x : ToBigFppfObj B S hS 𝒳 => x.base)
        (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) _)).symm
    have he_hom : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 (PA.obj a).base) eIso.hom := by
      apply IsHomLift.of_fac' _ _ _ (toBigFppfProj_obj B S hS 𝒳 _)
        ((toBigFppfProj_obj B S hS 𝒳 _).trans hb'E)
      rw [heIsoDef]
      show (toBigFppfProj B S hS 𝒳).map (eqToHom
        (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
          ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a))) = _
      simp only [eqToHom_map, toBigFppfProj_obj, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    have he_inv : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 (PA.obj a).base) eIso.inv := by
      apply IsHomLift.of_fac' _ _ _ ((toBigFppfProj_obj B S hS 𝒳 _).trans hb'E)
        (toBigFppfProj_obj B S hS 𝒳 _)
      rw [heIsoDef]
      show (toBigFppfProj B S hS 𝒳).map (eqToHom
        (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
          ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a)).symm) = _
      simp only [eqToHom_map, toBigFppfProj_obj, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    have hPAfiberIso : (PA.obj a).fiber ≅
        (A.map.app (.mk (op (PA.obj a).base.left.obj))).toFunctor.obj
          (ULift.up (Discrete.mk s_aPA)) :=
      (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId
          (.mk (op (PA.obj a).base.left.obj)))).symm.app _ ≪≫
        (asIso (ψ rfl hb'E _ eIso.hom he_hom ≫
          (𝒳.X.toSchPseudofunctor.mapId
            (.mk (op (PA.obj a).base.left.obj))).hom.toNatTrans.app _)) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality ((eqToHom hPAbaseLeft).op.toLoc))).app
          (ULift.up (Discrete.mk a.hom.left.hom))).symm ≪≫
        ((A.map.app (.mk (op (PA.obj a).base.left.obj))).toFunctor.mapIso
          (eqToIso hmapped2))
    exact ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.mapIso
        (eqToIso hmapped).symm) ≪≫
      ((Cat.Hom.toNatIso (A.map.naturality
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
          W.left.obj ⟶ (PA.obj a).base.left.obj).op.toLoc))).app
        (ULift.up (Discrete.mk s_aPA))) ≪≫
      ((𝒳.X.toSchPseudofunctor.map
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
          W.left.obj ⟶ (PA.obj a).base.left.obj).op.toLoc)).toFunctor.mapIso
        hPAfiberIso.symm)


  theorem psi_vertComp_inv_eq_inv (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U) (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hvertid : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
        ψ ha ha (𝟙 W) (𝟙 a) hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber) =
          𝟙 _))
    (hvertcomp : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W) (hc : c.base = W)
          (φ : a ⟶ b) (χ : b ⟶ c)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
          (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
        ψ ha hc (𝟙 W) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber) =
          (ψ ha hb (𝟙 W) φ hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber)) ≫
          (ψ hb hc (𝟙 W) χ hχ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber))))
    {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
    (ha : a.base = W) (hb : b.base = W) (e : a ≅ b)
    (he : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) e.hom)
    (heinv : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) e.inv) :
    ψ hb ha (𝟙 W) e.inv heinv ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj a.fiber) =
      inv (ψ ha hb (𝟙 W) e.hom he ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj b.fiber)) := by
    have h1 : (ψ hb ha (𝟙 W) e.inv heinv ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj a.fiber)) ≫
        (ψ ha hb (𝟙 W) e.hom he ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj b.fiber)) = 𝟙 _ := by
      have h := hvertcomp hb ha hb e.inv e.hom heinv he
      simp only [Iso.inv_hom_id] at h
      rw [← h]
      exact hvertid hb (IsHomLift.id ((toBigFppfProj_obj B S hS 𝒳 b).trans hb))
    have h2 : (ψ ha hb (𝟙 W) e.hom he ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj b.fiber)) ≫
        (ψ hb ha (𝟙 W) e.inv heinv ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj a.fiber)) = 𝟙 _ := by
      have h := hvertcomp ha hb ha e.hom e.inv he heinv
      simp only [Iso.hom_inv_id] at h
      rw [← h]
      exact hvertid ha (IsHomLift.id ((toBigFppfProj_obj B S hS 𝒳 a).trans ha))
    haveI : IsIso (ψ ha hb (𝟙 W) e.hom he ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj b.fiber)) :=
      ⟨⟨ψ hb ha (𝟙 W) e.inv heinv ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj a.fiber), h2, h1⟩⟩
    exact (IsIso.inv_eq_of_hom_inv_id h2).symm

  theorem atlasAlphaIso_hom_spec (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U) (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hvertid : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
        ψ ha ha (𝟙 W) (𝟙 a) hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber) =
          𝟙 _))
    (hvertcomp : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W) (hc : c.base = W)
          (φ : a ⟶ b) (χ : b ⟶ c)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
          (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
        ψ ha hc (𝟙 W) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber) =
          (ψ ha hb (𝟙 W) φ hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber)) ≫
          (ψ hb hc (𝟙 W) χ hχ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber))))
    {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (a : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))) (ha : a.left = W)
    (haPA : (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base = W) :
    ∃ (hbase : (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base.left.obj = a.left.left.obj)
      (s : (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base.left.obj ⟶ A.U) (hs : s = eqToHom hbase ≫ a.hom.left.hom)
      (H : (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).fiber ≅
        (A.map.app (.mk (op (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base.left.obj))).toFunctor.obj
          (ULift.up (Discrete.mk s)))
      (hmapped : ((schemeStack A.U).toSchPseudofunctor.map
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
            W.left.obj ⟶ (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base.left.obj).op.toLoc)).toFunctor.obj
          (ULift.up (Discrete.mk s)) =
        ULift.up (Discrete.mk (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom)))
      (hmapped2 : ((schemeStack A.U).toSchPseudofunctor.map
          ((eqToHom hbase).op.toLoc)).toFunctor.obj
          (ULift.up (Discrete.mk a.hom.left.hom)) =
        ULift.up (Discrete.mk s))
      (hb'E : (Over.map (ObjectProperty.homMk (𝒳.atlasStr A) : B.obj hAU ⟶ B.obj hS)).obj
            ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a) = (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base)
      (he : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base) (eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a))).hom),
      (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a ha haPA).hom =
        (((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)))).toFunctor.mapIso
            (eqToIso hmapped)).symm ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
              W.left.obj ⟶ (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base.left.obj).op.toLoc))).app
            (ULift.up (Discrete.mk s))) ≪≫
          ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
              W.left.obj ⟶ (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base.left.obj).op.toLoc)).toFunctor.mapIso H.symm)).hom ∧
      H.hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId
            (.mk (op (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base.left.obj)))).symm.app _ ≪≫
          (asIso (ψ rfl hb'E _ (eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a))).hom he ≫
            (𝒳.X.toSchPseudofunctor.mapId
              (.mk (op (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base.left.obj))).hom.toNatTrans.app _)) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality ((eqToHom hbase).op.toLoc))).app
            (ULift.up (Discrete.mk a.hom.left.hom))).symm ≪≫
          ((A.map.app (.mk (op (((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a))).base.left.obj))).toFunctor.mapIso
            (eqToIso hmapped2))).hom := by
    classical
    set PA : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⥤ ToBigFppfObj B S hS 𝒳 :=
      (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙ pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) with hPAdef
    have hPAbaseLeft : (PA.obj a).base.left.obj = a.left.left.obj := by
      have h1 : (PA.obj a).base =
          (Over.map (ObjectProperty.homMk (𝒳.atlasStr A) : B.obj hAU ⟶ B.obj hS)).obj
            ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a) :=
        congrArg (fun x : ToBigFppfObj B S hS 𝒳 => x.base)
          (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) _)
      rw [h1]
      rfl
    set s_aPA : (PA.obj a).base.left.obj ⟶ A.U :=
      eqToHom hPAbaseLeft ≫ a.hom.left.hom with hs_aPA
    have hmapped : ((schemeStack A.U).toSchPseudofunctor.map
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
          W.left.obj ⟶ (PA.obj a).base.left.obj).op.toLoc)).toFunctor.obj
        (ULift.up (Discrete.mk s_aPA)) =
        ULift.up (Discrete.mk (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom)) := by
      apply ULift.ext
      refine congrArg Discrete.mk ?_
      show ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
          W.left.obj ⟶ (PA.obj a).base.left.obj) ≫ s_aPA) = _
      rw [hs_aPA, ← Category.assoc, eqToHom_trans]
      exact congrArg (fun g => g ≫ a.hom.left.hom) (congrArg eqToHom (proof_irrel _ _))
    have hmapped2 : ((schemeStack A.U).toSchPseudofunctor.map
        ((eqToHom hPAbaseLeft).op.toLoc)).toFunctor.obj
        (ULift.up (Discrete.mk a.hom.left.hom)) =
        ULift.up (Discrete.mk s_aPA) := by
      apply ULift.ext
      exact congrArg Discrete.mk rfl
    set eIso : (PA.obj a) ≅ _ :=
      eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a)) with heIsoDef
    have hb'E : (Over.map (ObjectProperty.homMk (𝒳.atlasStr A) : B.obj hAU ⟶ B.obj hS)).obj
          ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a) = (PA.obj a).base :=
      (congrArg (fun x : ToBigFppfObj B S hS 𝒳 => x.base)
        (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) _)).symm
    have he_hom : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 (PA.obj a).base) eIso.hom := by
      apply IsHomLift.of_fac' _ _ _ (toBigFppfProj_obj B S hS 𝒳 _)
        ((toBigFppfProj_obj B S hS 𝒳 _).trans hb'E)
      rw [heIsoDef]
      show (toBigFppfProj B S hS 𝒳).map (eqToHom
        (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
          ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a))) = _
      simp only [eqToHom_map, toBigFppfProj_obj, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    set hPAfiberIso : (PA.obj a).fiber ≅
        (A.map.app (.mk (op (PA.obj a).base.left.obj))).toFunctor.obj
          (ULift.up (Discrete.mk s_aPA)) :=
      (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId
          (.mk (op (PA.obj a).base.left.obj)))).symm.app _ ≪≫
        (asIso (ψ rfl hb'E _ eIso.hom he_hom ≫
          (𝒳.X.toSchPseudofunctor.mapId
            (.mk (op (PA.obj a).base.left.obj))).hom.toNatTrans.app _)) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality ((eqToHom hPAbaseLeft).op.toLoc))).app
          (ULift.up (Discrete.mk a.hom.left.hom))).symm ≪≫
        ((A.map.app (.mk (op (PA.obj a).base.left.obj))).toFunctor.mapIso
          (eqToIso hmapped2)) with hhPAfiberIso
    exact ⟨hPAbaseLeft, s_aPA, rfl, hPAfiberIso, hmapped, hmapped2, hb'E, he_hom, rfl, rfl⟩

universe u₁ v₁

/-- Interchange of a pseudofunctor transport along an equality of base morphisms with the
image of a fibre morphism: transporting along the equality and then applying the fibre
morphism equals applying it and then transporting. -/
theorem pseudofunctor_map_eqToHom_comp {C : Type*} [Category C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁, u₁}} {x y : C} {f f' : x ⟶ y}
    (h : f = f') {a b : F.obj ⟨op y⟩} (k : a ⟶ b) :
    eqToHom (congrArg (fun g : x ⟶ y => (F.map g.op.toLoc).toFunctor.obj a) h) ≫
        (F.map f'.op.toLoc).toFunctor.map k =
      (F.map f.op.toLoc).toFunctor.map k ≫
        eqToHom (congrArg (fun g : x ⟶ y => (F.map g.op.toLoc).toFunctor.obj b) h) := by
  subst h
  simp

/-- Conjugation of an extracted morphism by vertical isomorphisms: applying the composition
formula to `e.inv ≫ φ ≫ e'.hom` expresses the extracted morphism as the composite of the
extracted inverse isomorphism corrected by `mapId`, the extracted morphism of `φ`, and the
image under the base transport of the corrected extracted forward isomorphism. -/
theorem psi_hcomp_conj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hcompψ : (∀ {W W' W'' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W') (hc : c.base = W'') (u : W ⟶ W') (v : W' ⟶ W'')
            (φ : a ⟶ b) (χ : b ⟶ c)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ)
            (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift v χ),
          ψ ha hc (u ≫ v) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) =
            ψ ha hb u φ hφ ≫
              (𝒳.X.toSchPseudofunctor.map
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.map
                (ψ hb hc v χ hχ) ≫
              (𝒳.X.toSchPseudofunctor.mapComp
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op.toLoc
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).inv.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                  c.fiber)))
    {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c d : ToBigFppfObj B S hS 𝒳}
    (ha : a.base = W) (hb : b.base = W) (hc : c.base = W') (hd : d.base = W')
    (e : b ≅ a) (heinv : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) e.inv)
    (e' : c ≅ d) (he' : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W') e'.hom)
    (u : W ⟶ W') (φ : b ⟶ c) (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ) :
    ψ ha hd ((𝟙 W ≫ u) ≫ 𝟙 W') ((e.inv ≫ φ) ≫ e'.hom)
        (by
          have h1 : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W ≫ u) (e.inv ≫ φ) := by
            have := heinv
            have := hφ
            infer_instance
          have := h1
          have := he'
          infer_instance) =
      (ψ ha hb (𝟙 W) e.inv heinv ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj b.fiber) ≫
        ψ hb hc u φ hφ) ≫
        ((𝒳.X.toSchPseudofunctor.map
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.map
          (ψ hc hd (𝟙 W') e'.hom he' ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W'.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber)) ≫
        eqToHom (congrArg
          (fun f : W.left.obj ⟶ W'.left.obj =>
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber))
          (show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u =
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ((𝟙 W ≫ u) ≫ 𝟙 W') from by simp))) := by
    have h1 := hcompψ ha hb hc (𝟙 W) u e.inv φ heinv hφ
    have hmid : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W ≫ u) (e.inv ≫ φ) := by
      have := heinv
      have := hφ
      infer_instance
    have h2 := hcompψ ha hc hd (𝟙 W ≫ u) (𝟙 W') (e.inv ≫ φ) e'.hom hmid he'
    refine h2.trans ?_
    refine (congrArg (fun t => t ≫
      (𝒳.X.toSchPseudofunctor.map
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W ≫ u)).op.toLoc).toFunctor.map
        (ψ hc hd (𝟙 W') e'.hom he') ≫
      (𝒳.X.toSchPseudofunctor.mapComp
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W')).op.toLoc
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W ≫ u)).op.toLoc).inv.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
          W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber)) h1).trans ?_
    have hnat' : (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op W.left.obj)))).toFunctor.map
          (ψ hb hc u φ hφ) ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc)).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
              W'.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj c.fiber)) =
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj b.fiber) ≫
        ψ hb hc u φ hφ :=
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.naturality _
    have e2 : (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc)).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W'.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj c.fiber) =
        (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W'.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj c.fiber) :=
      by rw [Category.comp_id]
    have hnat2' : eqToHom (congrArg
          (fun Y => (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op W.left.obj)))).toFunctor.obj Y) e2) ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
              W'.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj c.fiber)) =
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc)).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
              W'.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj c.fiber)) ≫
        eqToHom e2 := by
      rw [show eqToHom (congrArg
            (fun Y => (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op W.left.obj)))).toFunctor.obj Y) e2) =
          (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op W.left.obj)))).toFunctor.map (eqToHom e2) from
        (eqToHom_map _ _).symm]
      exact (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.naturality _
    have hB' : eqToHom e2 ≫
        (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.map
          (ψ hc hd (𝟙 W') e'.hom he' ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W'.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber)) =
      (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc)).toFunctor.map
          (ψ hc hd (𝟙 W') e'.hom he' ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W'.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber)) ≫
        eqToHom (congrArg
          (fun g => (𝒳.X.toSchPseudofunctor.map g).toFunctor.obj _) (Category.comp_id _).symm) :=
      pseudofunctor_map_eqToHom_comp (F := 𝒳.X.toSchPseudofunctor)
        (h := (show (Over.Hom.left u).hom = 𝟙 _ ≫ (Over.Hom.left u).hom from
          (Category.id_comp _).symm)) _
    simp [Pseudofunctor.mapComp_id_left_inv_app, Pseudofunctor.mapComp_id_right_inv_app,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom]
    have e3eq : ((Over.Hom.left u).hom.op.toLoc ≫
          𝟙 (⟨op W.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ)) =
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ((𝟙 W ≫ u) ≫ 𝟙 W')).op.toLoc := by simp
    have hsegA : ψ ha hb (𝟙 W) e.inv heinv ≫
          (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op W.left.obj)))).toFunctor.map
            (ψ hb hc u φ hφ) ≫
          eqToHom (congrArg
            (fun Y => (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op W.left.obj)))).toFunctor.obj Y) e2) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.obj
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                W'.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj c.fiber)) =
        ψ ha hb (𝟙 W) e.inv heinv ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj b.fiber) ≫
          ψ hb hc u φ hφ ≫ eqToHom e2 := by
      refine Eq.trans (congrArg (fun t => ψ ha hb (𝟙 W) e.inv heinv ≫
        (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op W.left.obj)))).toFunctor.map
          (ψ hb hc u φ hφ) ≫ t) hnat2') ?_
      refine Eq.trans (congrArg (fun t => ψ ha hb (𝟙 W) e.inv heinv ≫ t)
        (Category.assoc _ _ _).symm) ?_
      refine Eq.trans (congrArg (fun t => ψ ha hb (𝟙 W) e.inv heinv ≫ (t ≫ eqToHom e2)) hnat') ?_
      exact congrArg _ (Category.assoc _ _ _)
    have hsegB : eqToHom e2 ≫
          (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.map
            (ψ hc hd (𝟙 W') e'.hom he') ≫
          (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapId (.mk (op W'.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber)) ≫
          eqToHom (congrArg (fun g => (𝒳.X.toSchPseudofunctor.map g).toFunctor.obj _) e3eq) =
        (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc)).toFunctor.map
            (ψ hc hd (𝟙 W') e'.hom he' ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W'.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                  W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber)) ≫
          eqToHom (congrArg
            (fun f : W.left.obj ⟶ W'.left.obj =>
              (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                  W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber))
            (show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u =
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ((𝟙 W ≫ u) ≫ 𝟙 W') from by simp)) := by
      refine Eq.trans (congrArg (fun t => eqToHom e2 ≫ t) (Category.assoc _ _ _).symm) ?_
      refine Eq.trans (congrArg (fun t => eqToHom e2 ≫ (t ≫ eqToHom
        (congrArg (fun g => (𝒳.X.toSchPseudofunctor.map g).toFunctor.obj _) e3eq)))
        (CategoryTheory.Functor.map_comp _ _ _).symm) ?_
      refine Eq.trans (Category.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (· ≫ eqToHom
        (congrArg (fun g => (𝒳.X.toSchPseudofunctor.map g).toFunctor.obj _) e3eq)) hB') ?_
      refine Eq.trans (Category.assoc _ _ _) ?_
      refine Eq.trans (congrArg _ (eqToHom_trans _ _)) ?_
      rfl
    calc (ψ ha hb (𝟙 W) e.inv heinv ≫
            (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op W.left.obj)))).toFunctor.map
              (ψ hb hc u φ hφ) ≫
            eqToHom (congrArg
              (fun Y => (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op W.left.obj)))).toFunctor.obj Y) e2) ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.obj
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                  W'.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj c.fiber))) ≫
          (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.map
            (ψ hc hd (𝟙 W') e'.hom he') ≫
          (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapId (.mk (op W'.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber)) ≫
          eqToHom (congrArg (fun g => (𝒳.X.toSchPseudofunctor.map g).toFunctor.obj _) e3eq)
        = (ψ ha hb (𝟙 W) e.inv heinv ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj b.fiber) ≫
            ψ hb hc u φ hφ ≫ eqToHom e2) ≫
          (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.map
            (ψ hc hd (𝟙 W') e'.hom he') ≫
          (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapId (.mk (op W'.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber)) ≫
          eqToHom (congrArg (fun g => (𝒳.X.toSchPseudofunctor.map g).toFunctor.obj _) e3eq) :=
        congrArg (· ≫ _) hsegA
      _ = (ψ ha hb (𝟙 W) e.inv heinv ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj b.fiber) ≫
            ψ hb hc u φ hφ) ≫
          (eqToHom e2 ≫
            (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.map
              (ψ hc hd (𝟙 W') e'.hom he') ≫
            (𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc ≫ 𝟙 _)).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.mapId (.mk (op W'.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                  W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber)) ≫
            eqToHom (congrArg (fun g => (𝒳.X.toSchPseudofunctor.map g).toFunctor.obj _) e3eq)) :=
        by
          refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
          exact (congrArg (fun t => ψ ha hb (𝟙 W) e.inv heinv ≫ t)
            (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
      _ = (ψ ha hb (𝟙 W) e.inv heinv ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj b.fiber) ≫
            ψ hb hc u φ hφ) ≫
          ((𝒳.X.toSchPseudofunctor.map ((Over.Hom.left u).hom.op.toLoc)).toFunctor.map
              (ψ hc hd (𝟙 W') e'.hom he' ≫
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W'.left.obj))).hom.toNatTrans.app
                  ((𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                    W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber)) ≫
            eqToHom (congrArg
              (fun f : W.left.obj ⟶ W'.left.obj =>
                (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
                  ((𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hd.symm) :
                    W'.left.obj ⟶ d.base.left.obj)).op.toLoc).toFunctor.obj d.fiber))
              (show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u =
                  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ((𝟙 W ≫ u) ≫ 𝟙 W') from by simp))) :=
        congrArg _ hsegB

/-- Fibre component of the Grothendieck specification: whiskering the specification
square by the fibre projection identifies the extracted morphism, corrected by the target
cartesian lift, with the transport of the fibre component of the original morphism corrected
by the source cartesian lift. -/
theorem psi_hspec_fiber (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hspecψ : (∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ),
          (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W'.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
            (show (⟨W'.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩) =
            (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩)))
    {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
    (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
    (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ) :
    ψ ha hb u φ hφ ≫
        (𝒳.X.toSchPseudofunctor.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.map
          (𝟙 ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)) ≫
        (𝒳.X.toSchPseudofunctor.mapComp
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).inv.toNatTrans.app b.fiber =
      ((𝒳.X.toSchPseudofunctor.map
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.map φ.fiber ≫
        (𝒳.X.toSchPseudofunctor.mapComp
          φ.base.left.hom.op.toLoc
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).inv.toNatTrans.app b.fiber) ≫
        eqToHom (congrArg (fun g => (𝒳.X.toSchPseudofunctor.map g).toFunctor.obj b.fiber)
          (by
            have hbase := congrArg Pseudofunctor.CoGrothendieck.Hom.base (hspecψ ha hb u φ hφ)
            simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base] at hbase
            exact congrArg (fun g : W.left.obj ⟶ b.base.left.obj => g.op.toLoc) hbase.symm)) := by
    have h := Pseudofunctor.CoGrothendieck.Hom.congr (hspecψ ha hb u φ hφ)
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
      Category.id_comp] at h
    exact h

/-- Inverse of a fourfold composite of isomorphisms, with the middle factor given by an
isomorphism `Wa` whose inverse is named by `Va0`: the inverse composite followed by the
first factor's hom is the composite of the remaining inverses and `Va0`. -/
theorem atlasAlphaIso_inv_comp_aux {𝒞 : Type*} [Category 𝒞] {X0 X1 X2 X3 X4 : 𝒞}
    (i1 : X0 ≅ X1) (Wa : X1 ⟶ X2) [IsIso Wa] (i3 : X2 ≅ X3) (i4 : X3 ≅ X4)
    (Va0 : X2 ⟶ X1) (hVa : Va0 = inv Wa) (t : X0 ⟶ X1) (ht : t = i1.hom) :
    (i1 ≪≫ asIso Wa ≪≫ i3 ≪≫ i4).inv ≫ t = i4.inv ≫ i3.inv ≫ Va0 := by
  rw [ht]
  simp [hVa]

/-- Second step of the CoGrothendieck lift of `atlasAlphaIso`: combining the defining formula
for the fiber isomorphism `H_b` with the CoGrothendieck specification `hspecψ` shows that
`vert H_b.hom ≫ (CoGrothendieck.map A.map).map k₂` equals the CoGrothendieck image of
`pointFunctor_obj` at `b`. -/
private theorem atlasAlphaIso_coGrothendieck_step2
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hspecψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ),
          (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W'.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
            (show (⟨W'.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩) =
            (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩))
    (hmapId_hi : ∀ (T : Scheme.{u}) (y : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app y ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app y = 𝟙 _)
    (hvert_comp : ∀ {T T' : Scheme.{u}} {x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
        {z : 𝒳.X.toSchPseudofunctor.obj (.mk (op T'))}
        (φ : x ⟶ y) (f : T ⟶ T') (k : y ⟶ (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z),
        (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶ ⟨T, y⟩ from
          ⟨𝟙 T, φ ≫ (𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app y⟩) ≫
          (show (⟨T, y⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶ ⟨T', z⟩ from
            ⟨f, k⟩) =
          (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶ ⟨T', z⟩ from
            ⟨f, φ ≫ k⟩))
    (b : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)))
    (hbase_b : (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj =
      b.left.left.obj)
    (s_b : (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj ⟶
      A.U)
    (H_b : (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).fiber ≅
      (A.map.app (.mk (op (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj))).toFunctor.obj
        (ULift.up (Discrete.mk s_b)))
    (hmapped2_b : (((schemeStack A.U).toSchPseudofunctor.map
        (eqToHom hbase_b).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
          ULift.up (Discrete.mk b.hom.left.hom))) = ULift.up (Discrete.mk s_b))
    (hb'E_b : (Over.map (ObjectProperty.homMk (𝒳.atlasStr A) : B.obj hAU ⟶ B.obj hS)).obj
          ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj b) =
      (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base)
    (he_b : (toBigFppfProj B S hS 𝒳).IsHomLift
      (𝟙 (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base)
      (eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj b))).hom)
    (hH_b : H_b.hom =
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj))).inv.toNatTrans.app
        (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).fiber ≫
        (ψ rfl hb'E_b
          (𝟙 (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
            pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base)
          (eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
            ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj b))).hom he_b ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
            pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj))).hom.toNatTrans.app _) ≫
        ((Cat.Hom.toNatIso (A.map.naturality (eqToHom hbase_b).op.toLoc)).app
          (ULift.up (Discrete.mk b.hom.left.hom))).inv ≫
        ((A.map.app (.mk (op (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj))).toFunctor.mapIso
          (eqToIso hmapped2_b)).hom) :
    (show (⟨(((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj,
        (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).fiber⟩ :
        Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
      ⟨(((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj,
        (A.map.app (.mk (op (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj))).toFunctor.obj
          (ULift.up (Discrete.mk s_b))⟩ from
      ⟨𝟙 _, H_b.hom ≫ (𝒳.X.toSchPseudofunctor.mapId _).inv.toNatTrans.app _⟩) ≫
    (Pseudofunctor.CoGrothendieck.map A.map).map
      (show (⟨(((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
            pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj,
          ULift.up (Discrete.mk s_b)⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack A.U).toSchPseudofunctor) ⟶
        ⟨b.left.left.obj,
          (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
            ULift.up (Discrete.mk b.hom.left.hom))⟩ from
        ⟨eqToHom hbase_b, (eqToIso hmapped2_b).inv⟩) =
    (show (⟨(((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj,
        (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).fiber⟩ :
        Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
      ⟨b.left.left.obj,
        (A.map.app (.mk (op b.left.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
            ULift.up (Discrete.mk b.hom.left.hom))⟩ from
      let e_b := eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
        ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj b))
      ⟨e_b.hom.base.left.hom, e_b.hom.fiber⟩) := by
  let F := 𝒳.X.toSchPseudofunctor
  set PA : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⥤ ToBigFppfObj B S hS 𝒳 :=
    (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
      pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
  let vert : ∀ {T : Scheme.{u}} {x y : F.obj (.mk (op T))}, (x ⟶ y) →
      ((⟨T, x⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨T, y⟩) :=
    fun {T _ y} φ => ⟨𝟙 T, φ ≫ (F.mapId (.mk (op T))).inv.toNatTrans.app y⟩
  let cart : ∀ {T T' : Scheme.{u}} (h : T = T') (y : F.obj (.mk (op T'))),
      ((⟨T, (F.map (eqToHom h).op.toLoc).toFunctor.obj y⟩ :
        Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', y⟩) :=
    fun h _ => ⟨eqToHom h, 𝟙 _⟩
  let e_b := eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
    ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj b))
  let e_b_cg : (⟨(PA.obj b).base.left.obj, (PA.obj b).fiber⟩ :
        Pseudofunctor.CoGrothendieck F) ⟶
      ⟨b.left.left.obj,
        (A.map.app (.mk (op b.left.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
            ULift.up (Discrete.mk b.hom.left.hom))⟩ :=
    ⟨e_b.hom.base.left.hom, e_b.hom.fiber⟩
  have hmk_eq : ∀ {T T' : Scheme.{u}} {x : F.obj (.mk (op T))} {y : F.obj (.mk (op T'))}
      (f : T ⟶ T') {p q : x ⟶ (F.map f.op.toLoc).toFunctor.obj y}, p = q →
      (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', y⟩ from ⟨f, p⟩) = ⟨f, q⟩ := by
    intro _ _ _ _ _ _ _ hp; cases hp; rfl
  have hleft_cancel : ∀ {W X Z : Pseudofunctor.CoGrothendieck F}
      {v : W ⟶ X} {w : X ⟶ Z} {c : X ⟶ W} {e : W ⟶ Z},
      w = c ≫ e → v ≫ c = 𝟙 W → v ≫ w = e := by
    intro _ _ _ v w c e h1 h2; rw [h1, ← Category.assoc, h2, Category.id_comp]
  let Wb := ψ rfl hb'E_b (𝟙 (PA.obj b).base) e_b.hom he_b ≫
    (F.mapId (.mk (op (PA.obj b).base.left.obj))).hom.toNatTrans.app _
  have hH_cancel : H_b.hom ≫
      ((A.map.app (.mk (op (PA.obj b).base.left.obj))).toFunctor.map
          (eqToIso hmapped2_b).inv ≫
        (A.map.naturality (eqToHom hbase_b).op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk b.hom.left.hom))) =
      (F.mapId (.mk (op (PA.obj b).base.left.obj))).inv.toNatTrans.app (PA.obj b).fiber ≫
        Wb := by
    have hcancel : ∀ {X₀ X Y Z W : F.obj (.mk (op (PA.obj b).base.left.obj))}
        (f₁ : X₀ ⟶ X) (f₂ : X ⟶ Y) (e : Z ≅ Y) (m : Z ≅ W),
        (f₁ ≫ f₂ ≫ e.inv ≫ m.hom) ≫ (m.inv ≫ e.hom) = f₁ ≫ f₂ := by
      intro _ _ _ _ _ f₁ f₂ e m
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    let eNat := (Cat.Hom.toNatIso (A.map.naturality (eqToHom hbase_b).op.toLoc)).app
      (ULift.up (Discrete.mk b.hom.left.hom))
    let mIso := (A.map.app (.mk (op (PA.obj b).base.left.obj))).toFunctor.mapIso
      (eqToIso hmapped2_b)
    exact (congrArg (· ≫ _) hH_b).trans (hcancel _ _ eNat mIso)
  have hH_cg : (show (⟨(PA.obj b).base.left.obj, (PA.obj b).fiber⟩ :
        Pseudofunctor.CoGrothendieck F) ⟶
      ⟨b.left.left.obj,
        (A.map.app (.mk (op b.left.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
            ULift.up (Discrete.mk b.hom.left.hom))⟩ from
      ⟨eqToHom hbase_b,
        H_b.hom ≫
          ((A.map.app (.mk (op (PA.obj b).base.left.obj))).toFunctor.map
              (eqToIso hmapped2_b).inv ≫
            (A.map.naturality (eqToHom hbase_b).op.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk b.hom.left.hom)))⟩) =
    ⟨eqToHom hbase_b,
      (F.mapId (.mk (op (PA.obj b).base.left.obj))).inv.toNatTrans.app (PA.obj b).fiber ≫
        Wb⟩ :=
    hmk_eq (eqToHom hbase_b) hH_cancel
  have hWb_cart : (show (⟨(PA.obj b).base.left.obj,
        (F.map (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
          (rfl : (PA.obj b).base = (PA.obj b).base).symm) :
          (PA.obj b).base.left.obj ⟶ (PA.obj b).base.left.obj).op.toLoc).toFunctor.obj
          (PA.obj b).fiber⟩ : Pseudofunctor.CoGrothendieck F) ⟶
      ⟨b.left.left.obj,
        (A.map.app (.mk (op b.left.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
            ULift.up (Discrete.mk b.hom.left.hom))⟩ from ⟨eqToHom hbase_b, Wb⟩) =
      (show (⟨(PA.obj b).base.left.obj,
          (F.map (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
            (rfl : (PA.obj b).base = (PA.obj b).base).symm) :
            (PA.obj b).base.left.obj ⟶ (PA.obj b).base.left.obj).op.toLoc).toFunctor.obj
            (PA.obj b).fiber⟩ : Pseudofunctor.CoGrothendieck F) ⟶
          ⟨(PA.obj b).base.left.obj, (PA.obj b).fiber⟩ from
        ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
            (rfl : (PA.obj b).base = (PA.obj b).base).symm) :
          (PA.obj b).base.left.obj ⟶ (PA.obj b).base.left.obj), 𝟙 _⟩) ≫ e_b_cg := by
    have hspec := hspecψ rfl hb'E_b (𝟙 (PA.obj b).base) e_b.hom he_b
    have hWb_fib : Wb ≫ (F.mapId (.mk (op (PA.obj b).base.left.obj))).inv.toNatTrans.app _ =
        ψ rfl hb'E_b (𝟙 (PA.obj b).base) e_b.hom he_b :=
      (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (hmapId_hi _ _)).trans (Category.comp_id _))
    have hWb_eq : vert Wb =
        (show (⟨(PA.obj b).base.left.obj,
            (F.map (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
              (rfl : (PA.obj b).base = (PA.obj b).base).symm) :
              (PA.obj b).base.left.obj ⟶ (PA.obj b).base.left.obj).op.toLoc).toFunctor.obj
              (PA.obj b).fiber⟩ : Pseudofunctor.CoGrothendieck F) ⟶
          ⟨(PA.obj b).base.left.obj,
            (F.map (eqToHom hbase_b).op.toLoc).toFunctor.obj
              ((A.map.app (.mk (op b.left.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
                  ULift.up (Discrete.mk b.hom.left.hom)))⟩ from
          ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 (PA.obj b).base),
            ψ rfl hb'E_b (𝟙 (PA.obj b).base) e_b.hom he_b⟩) :=
      hmk_eq (𝟙 (PA.obj b).base.left.obj) hWb_fib
    have hlhs : (show (⟨(PA.obj b).base.left.obj,
          (F.map (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
            (rfl : (PA.obj b).base = (PA.obj b).base).symm) :
            (PA.obj b).base.left.obj ⟶ (PA.obj b).base.left.obj).op.toLoc).toFunctor.obj
            (PA.obj b).fiber⟩ : Pseudofunctor.CoGrothendieck F) ⟶
        ⟨b.left.left.obj,
          (A.map.app (.mk (op b.left.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
              ULift.up (Discrete.mk b.hom.left.hom))⟩ from
        ⟨eqToHom hbase_b, Wb⟩) = vert Wb ≫ cart hbase_b _ :=
      (hmk_eq (eqToHom hbase_b) (Category.comp_id Wb).symm).trans
        (hvert_comp Wb (eqToHom hbase_b) (𝟙 _)).symm
    exact hlhs.trans ((congrArg (· ≫ cart hbase_b _) hWb_eq).trans hspec)
  have hleft_id : vert ((F.mapId (.mk (op (PA.obj b).base.left.obj))).inv.toNatTrans.app
        (PA.obj b).fiber) ≫
      (show (⟨(PA.obj b).base.left.obj,
          (F.map (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
            (rfl : (PA.obj b).base = (PA.obj b).base).symm) :
            (PA.obj b).base.left.obj ⟶ (PA.obj b).base.left.obj).op.toLoc).toFunctor.obj
            (PA.obj b).fiber⟩ : Pseudofunctor.CoGrothendieck F) ⟶
          ⟨(PA.obj b).base.left.obj, (PA.obj b).fiber⟩ from
        ⟨eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
          (rfl : (PA.obj b).base = (PA.obj b).base).symm), 𝟙 _⟩) = 𝟙 _ :=
    (hvert_comp _ _ (𝟙 _)).trans
      (hmk_eq (𝟙 (PA.obj b).base.left.obj) (Category.comp_id _))
  refine ((hvert_comp H_b.hom (eqToHom hbase_b) _).trans
    (hH_cg.trans (hvert_comp _ (eqToHom hbase_b) Wb).symm)).trans ?_
  exact hleft_cancel hWb_cart hleft_id

/-- CoGrothendieck lift of `atlasAlphaIso` at a single slice object `b`: composing the
`atlasAlphaIso` morphism in the CoGrothendieck category of `𝒳.X.toSchPseudofunctor` with the
`pointFunctor_obj` identification equals the image under `CoGrothendieck.map A.map` of a
vertical morphism `k` (with `k.base = 𝟙 b.left.left.obj`) in the CoGrothendieck category of
`schemeStack A.U`. -/
private theorem atlasAlphaIso_coGrothendieck_lift
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hvertid : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
        ψ ha ha (𝟙 W) (𝟙 a) hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber) =
          𝟙 _)
    (hvertcomp : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W) (hc : c.base = W)
          (φ : a ⟶ b) (χ : b ⟶ c)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
          (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
        ψ ha hc (𝟙 W) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber) =
          (ψ ha hb (𝟙 W) φ hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber)) ≫
          (ψ hb hc (𝟙 W) χ hχ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber)))
    (hspecψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ),
          (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W'.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
            (show (⟨W'.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩) =
            (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩))
    (hmapId_hi : ∀ (T : Scheme.{u}) (y : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app y ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app y = 𝟙 _)
    (hvert_comp : ∀ {T T' : Scheme.{u}} {x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
        {z : 𝒳.X.toSchPseudofunctor.obj (.mk (op T'))}
        (φ : x ⟶ y) (f : T ⟶ T') (k : y ⟶ (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z),
        (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶ ⟨T, y⟩ from
          ⟨𝟙 T, φ ≫ (𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app y⟩) ≫
          (show (⟨T, y⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶ ⟨T', z⟩ from
            ⟨f, k⟩) =
          (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶ ⟨T', z⟩ from
            ⟨f, φ ≫ k⟩))
    (hcomp_vert : ∀ {T T' : Scheme.{u}} {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
        {y z : 𝒳.X.toSchPseudofunctor.obj (.mk (op T'))}
        (f : T ⟶ T') (k : x ⟶ (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)
        (χ : y ⟶ z),
        (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶ ⟨T', y⟩ from
          ⟨f, k⟩) ≫
          (show (⟨T', y⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶ ⟨T', z⟩ from
            ⟨𝟙 T', χ ≫ (𝒳.X.toSchPseudofunctor.mapId (.mk (op T'))).inv.toNatTrans.app z⟩) =
          (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶ ⟨T', z⟩ from
            ⟨f, k ≫ (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map χ⟩))
    (b : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)))
    (hbPA : (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base = b.left) :
    ∃ (k : (⟨b.left.left.obj,
          ULift.up (Discrete.mk
            (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : b.left = b.left).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b.hom))⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack A.U).toSchPseudofunctor) ⟶
        ⟨b.left.left.obj,
          (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
            ULift.up (Discrete.mk b.hom.left.hom))⟩),
      k.base = 𝟙 b.left.left.obj ∧
      (⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hbPA.symm) :
            b.left.left.obj ⟶
              (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
                pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj),
          (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp b rfl hbPA).hom⟩ :
        (⟨b.left.left.obj,
            (A.map.app (.mk (op b.left.left.obj))).toFunctor.obj
              (ULift.up (Discrete.mk
                (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : b.left = b.left).symm) ≫
                  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b.hom)))⟩ :
          Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
        ⟨(((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
            pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj,
          (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
            pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).fiber⟩) ≫
      (show (⟨(((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
            pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).base.left.obj,
          (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
            pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj b).fiber⟩ :
          Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
        ⟨b.left.left.obj,
          (A.map.app (.mk (op b.left.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
              ULift.up (Discrete.mk b.hom.left.hom))⟩ from
        let e_b := eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
          ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj b))
        ⟨e_b.hom.base.left.hom, e_b.hom.fiber⟩) =
      (Pseudofunctor.CoGrothendieck.map A.map).map k := by
  let F := 𝒳.X.toSchPseudofunctor
  let G := (schemeStack A.U).toSchPseudofunctor
  let Fmap := Pseudofunctor.CoGrothendieck.map A.map
  set PA : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⥤ ToBigFppfObj B S hS 𝒳 :=
    (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
      pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
  let vert : ∀ {T : Scheme.{u}} {x y : F.obj (.mk (op T))}, (x ⟶ y) →
      ((⟨T, x⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨T, y⟩) :=
    fun {T _ y} φ => ⟨𝟙 T, φ ≫ (F.mapId (.mk (op T))).inv.toNatTrans.app y⟩
  let cart : ∀ {T T' : Scheme.{u}} (h : T = T') (y : F.obj (.mk (op T'))),
      ((⟨T, (F.map (eqToHom h).op.toLoc).toFunctor.obj y⟩ :
        Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', y⟩) :=
    fun h _ => ⟨eqToHom h, 𝟙 _⟩
  have hmk_eq : ∀ {T T' : Scheme.{u}} {x : F.obj (.mk (op T))} {y : F.obj (.mk (op T'))}
      (f : T ⟶ T') {p q : x ⟶ (F.map f.op.toLoc).toFunctor.obj y}, p = q →
      (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', y⟩ from ⟨f, p⟩) = ⟨f, q⟩ := by
    intro _ _ _ _ _ _ _ hp; cases hp; rfl
  have hleft_cancel : ∀ {W X Z : Pseudofunctor.CoGrothendieck F}
      {v : W ⟶ X} {w : X ⟶ Z} {c : X ⟶ W} {e : W ⟶ Z},
      w = c ≫ e → v ≫ c = 𝟙 W → v ≫ w = e := by
    intro _ _ _ v w c e h1 h2; rw [h1, ← Category.assoc, h2, Category.id_comp]
  have hinv_cancel : ∀ {X Y Z : Pseudofunctor.CoGrothendieck F}
      {vi : Y ⟶ X} {v : X ⟶ Y} {u : Y ⟶ Z} {e : X ⟶ Z},
      v ≫ u = e → vi ≫ v = 𝟙 Y → vi ≫ e = u := by
    intro _ _ _ vi v u e h1 h2; rw [← h1, ← Category.assoc, h2, Category.id_comp]
  have hcombine_map : ∀ {U V W : Pseudofunctor.CoGrothendieck G}
      {X : Pseudofunctor.CoGrothendieck F}
      (f₁ : U ⟶ V) (f₂ : V ⟶ W)
      {α : Fmap.obj U ⟶ X} {e : X ⟶ Fmap.obj W} {h : Fmap.obj V ⟶ X},
      α = Fmap.map f₁ ≫ h → h ≫ e = Fmap.map f₂ → α ≫ e = Fmap.map (f₁ ≫ f₂) := by
    intro _ _ _ _ f₁ f₂ α e h h1 h2
    rw [h1, Category.assoc, h2, ← Fmap.map_comp]
  have hvert_id : ∀ {T : Scheme.{u}} (x : F.obj (.mk (op T))),
      vert (𝟙 x) = 𝟙 (⟨T, x⟩ : Pseudofunctor.CoGrothendieck F) := fun x =>
    Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (by simp [vert])
  have hvert_vert : ∀ {T : Scheme.{u}} {x y z : F.obj (.mk (op T))} (φ : x ⟶ y) (χ : y ⟶ z),
      vert φ ≫ vert χ = vert (φ ≫ χ) := fun {T _ _ z} φ χ => by
    simpa [vert, Category.assoc] using
      hvert_comp φ (𝟙 T) (χ ≫ (F.mapId (.mk (op T))).inv.toNatTrans.app z)
  obtain ⟨hbase_b, s_b, _hs_b, H_b, hmapped_b, hmapped2_b, hb'E_b, he_b, halpha_b, hH_b⟩ :=
    atlasAlphaIso_hom_spec B S hS 𝒳 A hAU ψ hvertid hvertcomp b rfl hbPA
  let e_b := eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
    ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj b))
  let e_b_cg : (⟨(PA.obj b).base.left.obj, (PA.obj b).fiber⟩ :
        Pseudofunctor.CoGrothendieck F) ⟶
      ⟨b.left.left.obj,
        (A.map.app (.mk (op b.left.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
            ULift.up (Discrete.mk b.hom.left.hom))⟩ :=
    ⟨e_b.hom.base.left.hom, e_b.hom.fiber⟩
  let k₁ : (⟨b.left.left.obj,
        ULift.up (Discrete.mk
          (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : b.left = b.left).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b.hom))⟩ :
        Pseudofunctor.CoGrothendieck G) ⟶
      ⟨(PA.obj b).base.left.obj, ULift.up (Discrete.mk s_b)⟩ :=
    ⟨eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hbPA.symm),
      (eqToIso hmapped_b).inv⟩
  let k₂ : (⟨(PA.obj b).base.left.obj, ULift.up (Discrete.mk s_b)⟩ :
        Pseudofunctor.CoGrothendieck G) ⟶
      ⟨b.left.left.obj,
        (show ULift.{u + 1} (Discrete (b.left.left.obj ⟶ A.U)) from
          ULift.up (Discrete.mk b.hom.left.hom))⟩ :=
    ⟨eqToHom hbase_b, (eqToIso hmapped2_b).inv⟩
  refine ⟨k₁ ≫ k₂, by simp [k₁, k₂, eqToHom_trans], ?_⟩
  have hstep1 : (⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hbPA.symm) :
            b.left.left.obj ⟶ (PA.obj b).base.left.obj),
          (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp b rfl hbPA).hom⟩ :
        (⟨b.left.left.obj,
            (A.map.app (.mk (op b.left.left.obj))).toFunctor.obj
              (ULift.up (Discrete.mk
                (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : b.left = b.left).symm) ≫
                  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b.hom)))⟩ :
          Pseudofunctor.CoGrothendieck F) ⟶
        ⟨(PA.obj b).base.left.obj, (PA.obj b).fiber⟩) =
      Fmap.map k₁ ≫ vert H_b.inv := by
    refine (Eq.trans ?_ (hcomp_vert _ _ H_b.inv).symm)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine halpha_b.trans ?_
    simp only [eqToHom_refl, Category.comp_id, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.mapIso_inv, Cat.Hom.toNatIso_hom, Category.assoc]
    rfl
  have hstep2 : vert H_b.hom ≫ Fmap.map k₂ = e_b_cg :=
    atlasAlphaIso_coGrothendieck_step2 B S hS 𝒳 A hAU ψ hspecψ hmapId_hi hvert_comp b
      hbase_b s_b H_b hmapped2_b hb'E_b he_b hH_b
  have hstep2' : vert H_b.inv ≫ e_b_cg = Fmap.map k₂ :=
    hinv_cancel hstep2
      ((hvert_vert H_b.inv H_b.hom).trans ((congrArg vert H_b.inv_hom_id).trans (hvert_id _)))
  exact hcombine_map k₁ k₂ hstep1 hstep2'

/-- One-leg naturality of `atlasAlphaIso` in the setting of `atlas_eRrep_alpha` and
`atlas_eRrep_extraction`: for a morphism `g : a ⟶ a'` of the slice over the atlas site
object, at the substituted bases `a.left` and `a'.left`, the atlas point isomorphism at `a`
followed by the extracted `pointFunctor` arrow at `g` equals the `A.map` naturality
transport at `g` followed by the transported atlas point isomorphism at `a'`. The extracted
arrow is identified through the composition formula `hcompψ` from `atlas_eRrep_extraction`
applied to `pointFunctor` object identifications and `PA.map g`, and the resulting
composite through the Grothendieck specification `hspecψ`. -/
theorem atlasAlphaIso_oneLeg_naturality (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U) (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hvertid : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
        ψ ha ha (𝟙 W) (𝟙 a) hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber) =
          𝟙 _))
    (hvertcomp : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W) (hc : c.base = W)
          (φ : a ⟶ b) (χ : b ⟶ c)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
          (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
        ψ ha hc (𝟙 W) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber) =
          (ψ ha hb (𝟙 W) φ hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber)) ≫
          (ψ hb hc (𝟙 W) χ hχ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber))))
    (hcompψ : (∀ {W W' W'' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W') (hc : c.base = W'') (u : W ⟶ W') (v : W' ⟶ W'')
            (φ : a ⟶ b) (χ : b ⟶ c)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ)
            (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift v χ),
          ψ ha hc (u ≫ v) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) =
            ψ ha hb u φ hφ ≫
              (𝒳.X.toSchPseudofunctor.map
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.map
                (ψ hb hc v χ hχ) ≫
              (𝒳.X.toSchPseudofunctor.mapComp
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op.toLoc
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).inv.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                  c.fiber)))
    (hspecψ : (∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ),
          (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W'.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
            (show (⟨W'.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩) =
            (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩))) :
    ∀ (a a' : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)))
      (haPA : ((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a)).base =
        a.left)
      (ha'PA : ((((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj a')).base =
        a'.left)
      (g : a ⟶ a')
      (hg : (toBigFppfProj B S hS 𝒳).IsHomLift g.left
        (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).map g)),
      (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a rfl haPA).hom ≫
          ψ haPA ha'PA g.left
            (((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
              pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).map g) hg =
        ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj a.left)))).toFunctor.map
            (@HodgeAtoms.Stack.homOfEq _ _ (yoneda.obj A.U) _
              (ULift.up (Discrete.mk
                (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a.left = a.left).symm) ≫
                  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom)))
              (((schemeStack A.U).toSchPseudofunctor.map
                  ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left).op.toLoc).toFunctor.obj
                (ULift.up (Discrete.mk
                  (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a'.left = a'.left).symm) ≫
                    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a'.hom))))
              (by
                change (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a.left = a.left).symm) ≫
                    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom) =
                  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left ≫
                    (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a'.left = a'.left).symm) ≫
                      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a'.hom)
                simp only [eqToHom_refl, Category.id_comp]
                exact (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Over.w g).symm).trans
                  (CategoryTheory.Functor.map_comp _ _ _)))) ≫
          ((A.map.naturality
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left).op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk
              (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a'.left = a'.left).symm) ≫
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a'.hom)))) ≫
        (𝒳.X.toSchPseudofunctor.map
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left).op.toLoc).toFunctor.map
          (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a' rfl ha'PA).hom := by
  intro a a' haPA ha'PA g hg
  classical
  let F := 𝒳.X.toSchPseudofunctor
  let G := (schemeStack A.U).toSchPseudofunctor
  set PA : Over (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⥤ ToBigFppfObj B S hS 𝒳 :=
    (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward ⋙
      pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
  let toCG : ToBigFppfObj B S hS 𝒳 ⥤ Pseudofunctor.CoGrothendieck F :=
    { obj := fun x => ⟨x.base.left.obj, x.fiber⟩
      map := fun {_ _} φ => ⟨φ.base.left.hom, φ.fiber⟩
      map_id := fun x => Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (by
        simp only [eqToHom_refl, Category.comp_id]
        exact toBigFppfObj_id_fiber B S hS x)
      map_comp := fun {_ _ _} φ χ => Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (by
        simp only [eqToHom_refl, Category.comp_id]
        exact toBigFppfObj_comp_fiber B S hS φ χ) }
  let vert : ∀ {T : Scheme.{u}} {x y : F.obj (.mk (op T))}, (x ⟶ y) →
      ((⟨T, x⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨T, y⟩) :=
    fun {T _ y} φ => ⟨𝟙 T, φ ≫ (F.mapId (.mk (op T))).inv.toNatTrans.app y⟩
  let cart : ∀ {T T' : Scheme.{u}} (h : T = T') (y : F.obj (.mk (op T'))),
      ((⟨T, (F.map (eqToHom h).op.toLoc).toFunctor.obj y⟩ :
        Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', y⟩) :=
    fun h _ => ⟨eqToHom h, 𝟙 _⟩
  have hmapId_hi : ∀ (T : Scheme.{u}) (y : F.obj (.mk (op T))),
      (F.mapId (.mk (op T))).hom.toNatTrans.app y ≫
        (F.mapId (.mk (op T))).inv.toNatTrans.app y = 𝟙 _ := by
    intro T y
    rw [← Cat.Hom.toNatIso_hom, ← Cat.Hom.toNatIso_inv]
    exact Iso.hom_inv_id_app _ _
  have hmapId_ih : ∀ (T : Scheme.{u}) (y : F.obj (.mk (op T))),
      (F.mapId (.mk (op T))).inv.toNatTrans.app y ≫
        (F.mapId (.mk (op T))).hom.toNatTrans.app y = 𝟙 _ := by
    intro T y
    rw [← Cat.Hom.toNatIso_hom, ← Cat.Hom.toNatIso_inv]
    exact Iso.inv_hom_id_app _ _
  have hvert_comp : ∀ {T T' : Scheme.{u}} {x y : F.obj (.mk (op T))} {z : F.obj (.mk (op T'))}
      (φ : x ⟶ y) (f : T ⟶ T') (k : y ⟶ (F.map f.op.toLoc).toFunctor.obj z),
      vert φ ≫ (show (⟨T, y⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', z⟩ from ⟨f, k⟩) =
        (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', z⟩ from ⟨f, φ ≫ k⟩) := by
    intro T T' x y z φ f k
    let c : (⟨T, y⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', z⟩ := ⟨f, k⟩
    have hid : 𝟙 (⟨T, y⟩ : Pseudofunctor.CoGrothendieck F) ≫ c = c := Category.id_comp c
    have hfib := Pseudofunctor.CoGrothendieck.Hom.congr hid
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
      Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, c] at hfib
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp f) ?_
    refine (Category.assoc φ _ _).trans ?_
    exact (congrArg (φ ≫ ·) (hfib.trans (congrArg (k ≫ eqToHom ·) (proof_irrel _ _)))).trans
      (Category.assoc φ k _).symm
  have hcomp_vert : ∀ {T T' : Scheme.{u}} {x : F.obj (.mk (op T))} {y z : F.obj (.mk (op T'))}
      (f : T ⟶ T') (k : x ⟶ (F.map f.op.toLoc).toFunctor.obj y) (χ : y ⟶ z),
      (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', y⟩ from ⟨f, k⟩) ≫ vert χ =
        (show (⟨T, x⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', z⟩ from
          ⟨f, k ≫ (F.map f.op.toLoc).toFunctor.map χ⟩) := by
    intro T T' x y z f k χ
    let c : (⟨T, (F.map f.op.toLoc).toFunctor.obj z⟩ :
        Pseudofunctor.CoGrothendieck F) ⟶ ⟨T', z⟩ := ⟨f, 𝟙 _⟩
    have hid : c ≫ 𝟙 (⟨T', z⟩ : Pseudofunctor.CoGrothendieck F) = c := Category.comp_id c
    have hfib := Pseudofunctor.CoGrothendieck.Hom.congr hid
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
      Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, Category.id_comp, c] at hfib
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id f) ?_
    change k ≫ (F.map f.op.toLoc).toFunctor.map
        (χ ≫ (F.mapId (.mk (op T'))).inv.toNatTrans.app z) ≫
      (F.mapComp (𝟙 T').op.toLoc f.op.toLoc).inv.toNatTrans.app z =
      (k ≫ (F.map f.op.toLoc).toFunctor.map χ) ≫ _
    have hmc : (F.map f.op.toLoc).toFunctor.map
        (χ ≫ (F.mapId (.mk (op T'))).inv.toNatTrans.app z) =
      (F.map f.op.toLoc).toFunctor.map χ ≫
        (F.map f.op.toLoc).toFunctor.map ((F.mapId (.mk (op T'))).inv.toNatTrans.app z) :=
      CategoryTheory.Functor.map_comp _ _ _
    refine Eq.trans (congrArg (k ≫ ·) (congrArg (· ≫ _) hmc)) ?_
    refine Eq.trans (congrArg (k ≫ ·) (Category.assoc _ _ _)) ?_
    exact (congrArg (fun t => k ≫ (F.map f.op.toLoc).toFunctor.map χ ≫ t)
      (hfib.trans (congrArg eqToHom (proof_irrel _ _)))).trans (Category.assoc _ _ _).symm
  have hvert_id : ∀ {T : Scheme.{u}} (x : F.obj (.mk (op T))),
      vert (𝟙 x) = 𝟙 (⟨T, x⟩ : Pseudofunctor.CoGrothendieck F) := fun x =>
    Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (by simp [vert])
  have hvert_vert : ∀ {T : Scheme.{u}} {x y z : F.obj (.mk (op T))} (φ : x ⟶ y) (χ : y ⟶ z),
      vert φ ≫ vert χ = vert (φ ≫ χ) := fun {T _ _ z} φ χ => by
    simpa [vert, Category.assoc] using
      hvert_comp φ (𝟙 T) (χ ≫ (F.mapId (.mk (op T))).inv.toNatTrans.app z)
  have hcart_iso : ∀ {T T' : Scheme.{u}} (h : T = T') (y : F.obj (.mk (op T'))),
      IsIso (cart h y) := by
    intro T T' h y
    subst h
    have hceq : cart rfl y = vert ((F.mapId (.mk (op T))).hom.toNatTrans.app y) :=
      Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp [cart, vert])
        (by simp [cart, vert, hmapId_hi])
    rw [hceq]
    refine ⟨⟨vert ((F.mapId (.mk (op T))).inv.toNatTrans.app y), ?_, ?_⟩⟩
    · exact (hvert_vert _ _).trans ((congrArg vert (hmapId_hi T y)).trans (hvert_id _))
    · exact (hvert_vert _ _).trans ((congrArg vert (hmapId_ih T y)).trans (hvert_id _))
  obtain ⟨k_a, hk_a_base, hk_a⟩ := atlasAlphaIso_coGrothendieck_lift B S hS 𝒳 A hAU ψ
    hvertid hvertcomp hspecψ hmapId_hi hvert_comp hcomp_vert a haPA
  obtain ⟨k_a', hk_a'_base, hk_a'⟩ := atlasAlphaIso_coGrothendieck_lift B S hS 𝒳 A hAU ψ
    hvertid hvertcomp hspecψ hmapId_hi hvert_comp hcomp_vert a' ha'PA
  let e_a := eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
    ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a))
  let e_a' := eqToIso (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
    ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a'))
  let c_a := cart (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) (PA.obj a).fiber
  let c_a' := cart (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha'PA.symm) (PA.obj a').fiber
  have : IsIso c_a' := hcart_iso _ _
  have : IsIso (toCG.map e_a'.hom) := inferInstanceAs (IsIso (toCG.mapIso e_a').hom)
  have hmg : HodgeAtoms.Stack.pt (yoneda.obj A.U)
        (ULift.up (Discrete.mk
          (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a.left = a.left).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom))) =
      HodgeAtoms.Stack.pt (yoneda.obj A.U)
        ((G.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left).op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk
            (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a'.left = a'.left).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a'.hom)))) := by
    change (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a.left = a.left).symm) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom) =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left ≫
        (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a'.left = a'.left).symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a'.hom)
    simp only [eqToHom_refl, Category.id_comp]
    exact (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Over.w g).symm).trans
      (CategoryTheory.Functor.map_comp _ _ _)
  let m_g : (⟨a.left.left.obj,
        ULift.up (Discrete.mk
          (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a.left = a.left).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom))⟩ :
        Pseudofunctor.CoGrothendieck G) ⟶
      ⟨a'.left.left.obj,
        ULift.up (Discrete.mk
          (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a'.left = a'.left).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a'.hom))⟩ :=
    ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left,
      @HodgeAtoms.Stack.homOfEq _ _ (yoneda.obj A.U) _ _ _ hmg⟩
  obtain ⟨hWa, hWbase, hWa'⟩ := siteToSchemeStack_map B hAU
    ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.map g)
  let g_map := (eqToIso hWa).inv ≫
    (siteToSchemeStack B hAU).map
      ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.map g) ≫
    (eqToIso hWa').hom
  have hg_map_base : g_map.base = g.left.left.hom := by
    have haux : ∀ {p p' q q' : Pseudofunctor.CoGrothendieck G}
        (hp : p = p') (hq : q = q') (m : p ⟶ q) (f : p'.base ⟶ q'.base),
        HEq m.base f → ((eqToIso hp).inv ≫ m ≫ (eqToIso hq).hom).base = f := by
      intro p p' q q' hp hq m f hb
      subst hp; subst hq
      simpa using eq_of_heq hb
    exact haux hWa hWa' _ g.left.left.hom hWbase
  have hPA_map_cg : toCG.map (PA.map g) ≫ toCG.map e_a'.hom =
      toCG.map e_a.hom ≫ (Pseudofunctor.CoGrothendieck.map A.map).map g_map := by
    rw [← CategoryTheory.Functor.map_comp,
      show PA.map g ≫ e_a'.hom = e_a.hom ≫ (e_a.inv ≫ PA.map g ≫ e_a'.hom) by simp,
      CategoryTheory.Functor.map_comp]
    congr 1
    have hCG_heq : ∀ {u v u' v' : Pseudofunctor.CoGrothendieck F}
        (hu : u = u') (hv : v = v')
        {p q : Pseudofunctor.CoGrothendieck F}
        (hp : p = u') (hq : q = v')
        (f₁ : u ⟶ v) (f₂ : p ⟶ q),
        HEq f₁.base f₂.base → HEq f₁.fiber f₂.fiber →
        (eqToIso hu).inv ≫ f₁ ≫ (eqToIso hv).hom =
          (eqToIso hp).inv ≫ f₂ ≫ (eqToIso hq).hom := by
      intro u v u' v' hu hv p q hp hq f₁ f₂ hb hf
      subst hu; subst hv; subst hp; subst hq
      simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
      cases f₁; cases f₂; dsimp at hb hf
      cases eq_of_heq hb; cases eq_of_heq hf; rfl
    have hL : toCG.map (e_a.inv ≫ PA.map g ≫ e_a'.hom) =
        (eqToIso (congrArg toCG.obj (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map
          (str_atlasMap 𝒳 A) ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a)))).inv ≫
        toCG.map (PA.map g) ≫
        (eqToIso (congrArg toCG.obj (pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map
          (str_atlasMap 𝒳 A) ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.obj a')))).hom := by
      simp [e_a, e_a', CategoryTheory.Functor.map_comp, eqToHom_map]
    have hR : (Pseudofunctor.CoGrothendieck.map A.map).map g_map =
        (eqToIso (congrArg (Pseudofunctor.CoGrothendieck.map A.map).obj hWa)).inv ≫
        (Pseudofunctor.CoGrothendieck.map A.map).map
          ((siteToSchemeStack B hAU).map
            ((Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)).iteratedSliceForward.map g)) ≫
        (eqToIso (congrArg (Pseudofunctor.CoGrothendieck.map A.map).obj hWa')).hom := by
      simp [g_map, CategoryTheory.Functor.map_comp, eqToHom_map]
    rw [hL, hR]
    exact hCG_heq _ _ _ _ (toCG.map (PA.map g)) _
      ((pointFunctor_map_base_heq B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) _).trans
        hWbase.symm)
      (pointFunctor_map_fiber_heq B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) _)
  let lhs_cg : (⟨a.left.left.obj,
        (A.map.app (.mk (op a.left.left.obj))).toFunctor.obj
          (ULift.up (Discrete.mk
            (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a.left = a.left).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom)))⟩ :
        Pseudofunctor.CoGrothendieck F) ⟶
      ⟨a'.left.left.obj,
        (F.map (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha'PA.symm) :
          a'.left.left.obj ⟶ (PA.obj a').base.left.obj).op.toLoc).toFunctor.obj
          (PA.obj a').fiber⟩ :=
    ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left,
      (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a rfl haPA).hom ≫
        ψ haPA ha'PA g.left (PA.map g) hg⟩
  let rhs_cg : (⟨a.left.left.obj,
        (A.map.app (.mk (op a.left.left.obj))).toFunctor.obj
          (ULift.up (Discrete.mk
            (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a.left = a.left).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom)))⟩ :
        Pseudofunctor.CoGrothendieck F) ⟶
      ⟨a'.left.left.obj,
        (F.map (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha'PA.symm) :
          a'.left.left.obj ⟶ (PA.obj a').base.left.obj).op.toLoc).toFunctor.obj
          (PA.obj a').fiber⟩ :=
    ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left,
      ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj a.left)))).toFunctor.map
          (@HodgeAtoms.Stack.homOfEq _ _ (yoneda.obj A.U) _ _ _ hmg) ≫
        (A.map.naturality ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left).op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk
            (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (rfl : a'.left = a'.left).symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a'.hom)))) ≫
        (F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left).op.toLoc).toFunctor.map
          (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a' rfl ha'PA).hom⟩
  have hmain : lhs_cg = rhs_cg := by
    apply (cancel_mono (c_a' ≫ toCG.map e_a'.hom)).mp
    have hL : lhs_cg ≫ c_a' ≫ toCG.map e_a'.hom =
        (Pseudofunctor.CoGrothendieck.map A.map).map (k_a ≫ g_map) := by
      let ψ_cg : (⟨a.left.left.obj,
            (F.map (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
              a.left.left.obj ⟶ (PA.obj a).base.left.obj).op.toLoc).toFunctor.obj
              (PA.obj a).fiber⟩ : Pseudofunctor.CoGrothendieck F) ⟶
          ⟨a'.left.left.obj,
            (F.map (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha'PA.symm) :
              a'.left.left.obj ⟶ (PA.obj a').base.left.obj).op.toLoc).toFunctor.obj
              (PA.obj a').fiber⟩ :=
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g.left, ψ haPA ha'PA g.left (PA.map g) hg⟩
      have hl1 : lhs_cg = vert (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a rfl haPA).hom ≫
          ψ_cg :=
        (hvert_comp _ _ _).symm
      rw [hl1, Category.assoc, ← Category.assoc ψ_cg c_a',
        show ψ_cg ≫ c_a' = c_a ≫ toCG.map (PA.map g) from
          hspecψ haPA ha'PA g.left (PA.map g) hg]
      have hl2 : vert (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a rfl haPA).hom ≫ c_a =
          ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) haPA.symm) :
              a.left.left.obj ⟶ (PA.obj a).base.left.obj),
            (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a rfl haPA).hom⟩ :=
        (hvert_comp (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a rfl haPA).hom _ (𝟙 _)).trans
          (Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (by simp))
      refine Eq.trans (congrArg (vert _ ≫ ·) (Category.assoc c_a _ _)) ?_
      refine Eq.trans (Category.assoc (vert _) c_a _).symm ?_
      refine Eq.trans (congrArg (· ≫ _) hl2) ?_
      refine Eq.trans (congrArg (_ ≫ ·) hPA_map_cg) ?_
      refine Eq.trans (Category.assoc _ _ _).symm ?_
      exact (congrArg (· ≫ _) hk_a).trans (CategoryTheory.Functor.map_comp _ _ _).symm
    have hR : rhs_cg ≫ c_a' ≫ toCG.map e_a'.hom =
        (Pseudofunctor.CoGrothendieck.map A.map).map (m_g ≫ k_a') := by
      have hr1 : rhs_cg = (Pseudofunctor.CoGrothendieck.map A.map).map m_g ≫
          vert (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a' rfl ha'PA).hom :=
        (hcomp_vert _ _ _).symm
      have hr2 : vert (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a' rfl ha'PA).hom ≫ c_a' =
          ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha'PA.symm) :
              a'.left.left.obj ⟶ (PA.obj a').base.left.obj),
            (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a' rfl ha'PA).hom⟩ :=
        (hvert_comp (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a' rfl ha'PA).hom _ (𝟙 _)).trans
          (Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (by simp))
      refine Eq.trans (congrArg (· ≫ _) hr1) ?_
      refine Eq.trans (Category.assoc _ _ _) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (Category.assoc (vert _) c_a' _).symm) ?_
      refine Eq.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) hr2)) ?_
      exact (congrArg (_ ≫ ·) hk_a').trans (CategoryTheory.Functor.map_comp _ _ _).symm
    rw [hL, hR]
    congr 1
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · change k_a.base ≫ g_map.base = m_g.base ≫ k_a'.base
      rw [hk_a_base, hg_map_base, hk_a'_base]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (yoneda.obj A.U) _ _).elim _ _
  have hstrip : ∀ {X Y : F.obj (.mk (op a.left.left.obj))} (p q : X ⟶ Y) (h : Y = Y),
      p = q ≫ eqToHom h → p = q := by
    intro _ _ p q h hp; rw [eqToHom_refl, Category.comp_id] at hp; exact hp
  have hfib : lhs_cg.fiber = rhs_cg.fiber :=
    hstrip _ _ _ (Pseudofunctor.CoGrothendieck.Hom.congr hmain)
  exact hfib.trans (Category.assoc _ _ _)

end HodgeAtoms.Stack.StacksBridge
