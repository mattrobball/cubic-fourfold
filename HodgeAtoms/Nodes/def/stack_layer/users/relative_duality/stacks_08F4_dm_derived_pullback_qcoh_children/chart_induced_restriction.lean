module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image along an étale chart is restriction to composite charts.
Its adjoint is evaluated by section pairs and it transports the structure morphism. -/
@[blueprint "chart_induced_restriction"]
theorem chartInducedRestriction (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    let x := Z.v
    let J := etaleTopology Y.toSchPseudofunctor
    let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism x hY (algebraicSpace_isDeligneMumford Z.V)
    ∀ (hDense : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z)),
    letI := hDense
    let F := (sliceChartFunctor hY Z).sheafPushforwardContinuous (Type (u + 1)) K (J.over Z)
    ∃ e : η.geometric.L ≅ J.overPullback (Type (u + 1)) Z ⋙ F,
      (∀ (M : Sheaf J (Type (u + 1)))
        (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
        (a : M.obj.obj (op V))
        (s : ((sectionPairFunctor x hY (algebraicSpace_isDeligneMumford Z.V)).obj V).obj.obj (op W)),
        let α := e.hom.app M
        let mate := η.geometric.adj.homEquiv M _ α
        (mate.hom.app (op V) a).hom.app (op W) s =
          M.obj.map (show sliceChartObj Z W ⟶ V from EtaleSiteHom.mk s.1 s.2.symm).op a) ∧
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
          η.geometric).hom.app R ≫
          (sheafCompose K (forget CommRingCat.{u + 1})).map η.structureMap =
        e.hom.app ((sheafCompose J (forget CommRingCat.{u + 1})).obj R) ≫
          (sheafCompose K (forget CommRingCat.{u + 1})).map
            (normalChartSliceStructureIso hY Z).hom := by
  intro x J K R η hDense F
  let S := structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor
  have hComparison : ∃ e : η.geometric.L ≅ J.overPullback (Type (u + 1)) Z ⋙ F,
      (∀ (M : Sheaf J (Type (u + 1)))
        (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
        (a : M.obj.obj (op V))
        (s : ((sectionPairFunctor x hY (algebraicSpace_isDeligneMumford Z.V)).obj V).obj.obj (op W)),
        let α := e.hom.app M
        let mate := η.geometric.adj.homEquiv M _ α
        (mate.hom.app (op V) a).hom.app (op W) s =
          M.obj.map (show sliceChartObj Z W ⟶ V from EtaleSiteHom.mk s.1 s.2.symm).op a) := by
    let hT := algebraicSpace_isDeligneMumford Z.V
    let Fsite := sliceChartFunctor hY Z
    let H := Fsite ⋙ Over.forget Z
    let : Fsite.IsDenseSubsite K (J.over Z) := hDense
    let : H.IsCocontinuous K J :=
      ⟨fun {W} S' hS' => Fsite.cover_lift K (J.over Z) ((Over.forget Z).cover_lift (J.over Z) J hS')⟩
    let P₁ := (Over.forget Z).sheafPushforwardContinuous (Type (u + 1)) (J.over Z) J
    let P₂ := F
    let R₁ := (Over.forget Z).sheafPushforwardCocontinuous (Type (u + 1)) (J.over Z) J
    let R₂ := Fsite.sheafPushforwardCocontinuous (Type (u + 1)) K (J.over Z)
    let adj₁ : P₁ ⊣ R₁ := (Over.forget Z).sheafAdjunctionCocontinuous (Type (u + 1)) (J.over Z) J
    let adj₂ : P₂ ⊣ R₂ := Fsite.sheafAdjunctionCocontinuous (Type (u + 1)) K (J.over Z)
    let adjP : P₁ ⋙ P₂ ⊣ R₂ ⋙ R₁ := adj₁.comp adj₂
    let g := η.geometric
    let uF := sectionPairFunctor x hY hT
    have hα_chartMorph :
        ∀ {W' W : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor}
          (f : W' ⟶ W) (S' : Scheme.{u}ᵒᵖ) (y : W'.V.obj.obj S'),
          ((sliceChartMorphism hY Z f).α S' y).hom = (x.app ⟨S'⟩).toFunctor.map (f.α S' y).hom := by
      intro W' W f S' y
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (sliceChartMorphism hY Z f).iso ⟨S'⟩)).hom.app (ULift.up (Discrete.mk y)) = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    let βComp (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
        (uF.obj V).obj ≅ H.op ⋙ yoneda.obj V :=
      NatIso.ofComponents
        (fun W =>
          Equiv.toIso
            { toFun := fun s => EtaleSiteHom.mk s.1 s.2.symm
              invFun := fun k => ⟨k.φ, k.iso.symm⟩
              left_inv := fun s => by cases s; rfl
              right_inv := fun k => by cases k; rfl })
        (fun {W W'} f => by
          ext ⟨φ, η'⟩
          let s' := (sectionPairPresheaf x V hY hT).map f ⟨φ, η'⟩
          refine EtaleSiteHom.ext_α rfl (fun S' y => heq_of_eq ?_)
          have hLHS :
              (EtaleSiteHom.α (EtaleSiteHom.mk s'.1 s'.2.symm) S' y).hom =
              (x.app ⟨S'⟩).toFunctor.map (f.unop.α S' y).hom ≫
                (η'.inv.as.app ⟨S'⟩).toNatTrans.app
                  (ULift.up (Discrete.mk (f.unop.φ.hom.app S' y))) := by
            change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              s'.2.symm ⟨S'⟩)).hom.app (ULift.up (Discrete.mk y)) = _
            rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
            rfl
          let k : sliceChartObj Z W.unop ⟶ V := EtaleSiteHom.mk φ η'.symm
          have hRHS :
              (EtaleSiteHom.α (H.map f.unop ≫ k) S' y).hom =
              (x.app ⟨S'⟩).toFunctor.map (f.unop.α S' y).hom ≫
                (η'.inv.as.app ⟨S'⟩).toNatTrans.app
                  (ULift.up (Discrete.mk (f.unop.φ.hom.app S' y))) := by
            have hc : (EtaleSiteHom.α (H.map f.unop ≫ k) S' y).hom =
                ((sliceChartMorphism hY Z f.unop).α S' y).hom ≫
                  (k.α S' (f.unop.φ.hom.app S' y)).hom := by
              change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (H.map f.unop ≫ k).iso ⟨S'⟩)).hom.app
                  (ULift.up (Discrete.mk y)) = _
              rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
              rfl
            erw [hc, hα_chartMorph]
            congr 1
            change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η'.symm ⟨S'⟩)).hom.app
              (ULift.up (Discrete.mk (f.unop.φ.hom.app S' y))) = _
            rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
            rfl
          exact hLHS.trans hRHS.symm)
    let β : uF ⋙ sheafToPresheaf K (Type (u + 1)) ≅
        yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj H.op :=
      NatIso.ofComponents βComp (fun {V V'} h => by
        ext W ⟨φ, η'⟩
        let s' := ((uF.map h).hom.app W) ⟨φ, η'⟩
        refine EtaleSiteHom.ext_α rfl (fun S' y => heq_of_eq ?_)
        have hLHS :
            (EtaleSiteHom.α (EtaleSiteHom.mk s'.1 s'.2.symm) S' y).hom =
            (η'.inv.as.app ⟨S'⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
              (h.α S' (φ.hom.app S' y)).hom := by
          change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            s'.2.symm ⟨S'⟩)).hom.app (ULift.up (Discrete.mk y)) = _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          rfl
        have hRHS :
            (EtaleSiteHom.α (EtaleSiteHom.mk φ η'.symm ≫ h) S' y).hom =
            (η'.inv.as.app ⟨S'⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
              (h.α S' (φ.hom.app S' y)).hom := by
          have hc : (EtaleSiteHom.α (EtaleSiteHom.mk φ η'.symm ≫ h) S' y).hom =
              (EtaleSiteHom.α (EtaleSiteHom.mk φ η'.symm) S' y).hom ≫
                (h.α S' (φ.hom.app S' y)).hom := by
            change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (EtaleSiteHom.mk φ η'.symm ≫ h).iso ⟨S'⟩)).hom.app
                (ULift.up (Discrete.mk y)) = _
            rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
            rfl
          rw [hc]
          congr 1
          change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η'.symm ⟨S'⟩)).hom.app
            (ULift.up (Discrete.mk y)) = _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          rfl
        exact hLHS.trans hRHS.symm)
    let αHom : uF ⟶ yoneda ⋙ presheafToSheaf J (Type (u + 1)) ⋙ P₁ ⋙ P₂ :=
      { app := fun V =>
          ObjectProperty.homMk
            ((β.hom.app V) ≫ Functor.whiskerLeft H.op (toSheafify J (yoneda.obj V)))
        naturality := fun {V V'} h => by
          apply ObjectProperty.hom_ext
          have hβ := β.hom.naturality h
          have hS := toSheafify_naturality J (yoneda.map h)
          change (uF.map h).hom ≫
              (β.hom.app V' ≫ Functor.whiskerLeft H.op (toSheafify J (yoneda.obj V'))) =
            (β.hom.app V ≫ Functor.whiskerLeft H.op (toSheafify J (yoneda.obj V))) ≫
              Functor.whiskerLeft H.op ((presheafToSheaf J (Type (u + 1))).map (yoneda.map h)).hom
          erw [← Category.assoc, hβ, Category.assoc, Category.assoc]
          congr 1
          change Functor.whiskerLeft H.op (yoneda.map h ≫ toSheafify J (yoneda.obj V')) =
            Functor.whiskerLeft H.op (toSheafify J (yoneda.obj V) ≫
              ((presheafToSheaf J (Type (u + 1))).map (yoneda.map h)).hom)
          rw [hS] }
    have hαIso : ∀ V, IsIso (αHom.app V) := fun V => by
      have : Presheaf.IsLocallyInjective K (Functor.whiskerLeft H.op (toSheafify J (yoneda.obj V))) :=
        Presheaf.isLocallyInjective_whisker K J H (toSheafify J (yoneda.obj V))
      have : Presheaf.IsLocallySurjective K (Functor.whiskerLeft H.op (toSheafify J (yoneda.obj V))) :=
        Presheaf.isLocallySurjective_whisker K J H (toSheafify J (yoneda.obj V))
      have : Presheaf.IsLocallyInjective K (αHom.app V).hom := by
        change Presheaf.IsLocallyInjective K
          ((β.hom.app V) ≫ Functor.whiskerLeft H.op (toSheafify J (yoneda.obj V)))
        infer_instance
      have : Presheaf.IsLocallySurjective K (αHom.app V).hom := by
        change Presheaf.IsLocallySurjective K
          ((β.hom.app V) ≫ Functor.whiskerLeft H.op (toSheafify J (yoneda.obj V)))
        infer_instance
      have : Sheaf.IsLocallyInjective (αHom.app V) := by
        rwa [← Sheaf.isLocallyInjective_sheafToPresheaf_map_iff]
      have : Sheaf.IsLocallySurjective (αHom.app V) := by
        rwa [← Sheaf.isLocallySurjective_sheafToPresheaf_map_iff]
      exact (Sheaf.isLocallyBijective_iff_isIso (αHom.app V)).1 ⟨inferInstance, inferInstance⟩
    have : IsIso αHom := (NatTrans.isIso_iff_isIso_app αHom).mpr hαIso
    let αIso : uF ≅ yoneda ⋙ presheafToSheaf J (Type (u + 1)) ⋙ P₁ ⋙ P₂ := asIso αHom
    let eR_val_comp (G : Sheaf K (Type (u + 1))) :
        (g.R.obj G).obj ≅ ((R₂ ⋙ R₁).obj G).obj :=
      NatIso.ofComponents
        (fun V =>
          Equiv.toIso
            ((Iso.homFromEquiv (αIso.app V.unop)).trans
              ((adjP.homEquiv ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V.unop)) G).trans
                (((sheafificationAdjunction J (Type (u + 1))).homEquiv
                    (yoneda.obj V.unop) ((R₂ ⋙ R₁).obj G)).trans
                  yonedaEquiv))))
        (fun {V W} f => by
          ext φ
          change yonedaEquiv
              ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W.unop)
                ((R₂ ⋙ R₁).obj G)
                (adjP.homEquiv ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W.unop)) G
                  (αIso.inv.app W.unop ≫ uF.map f.unop ≫ φ))) =
            ((R₂ ⋙ R₁).obj G).obj.map f
              (yonedaEquiv
                ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V.unop)
                  ((R₂ ⋙ R₁).obj G)
                  (adjP.homEquiv ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V.unop)) G
                    (αIso.inv.app V.unop ≫ φ))))
          have hnat := αIso.inv.naturality f.unop
          dsimp only [Functor.comp_map] at hnat
          erw [← reassoc_of% hnat]
          erw [adjP.homEquiv_naturality_left,
            (sheafificationAdjunction J (Type (u + 1))).homEquiv_naturality_left,
            yonedaEquiv_naturality]
          rfl)
    let eR : g.R ≅ R₂ ⋙ R₁ :=
      NatIso.ofComponents
        (fun G => (fullyFaithfulSheafToPresheaf J (Type (u + 1))).preimageIso (eR_val_comp G))
        (fun {G₁ G₂} ψ => by
          apply (fullyFaithfulSheafToPresheaf J (Type (u + 1))).map_injective
          ext V φ
          change yonedaEquiv
              ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V.unop)
                ((R₂ ⋙ R₁).obj G₂)
                (adjP.homEquiv ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V.unop)) G₂
                  (αIso.inv.app V.unop ≫ φ ≫ ψ))) =
            ((R₂ ⋙ R₁).map ψ).hom.app V
              (yonedaEquiv
                ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V.unop)
                  ((R₂ ⋙ R₁).obj G₁)
                  (adjP.homEquiv ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V.unop)) G₁
                    (αIso.inv.app V.unop ≫ φ))))
          erw [← Category.assoc, adjP.homEquiv_naturality_right,
            (sheafificationAdjunction J (Type (u + 1))).homEquiv_naturality_right]
          rfl)
    let e₀ : g.L ≅ P₁ ⋙ P₂ := Adjunction.leftAdjointUniq (g.adj.ofNatIsoRight eR) adjP
    refine ⟨e₀, ?_⟩
    intro M V W a s
    dsimp only
    let mate := g.adj.homEquiv M ((P₁ ⋙ P₂).obj M) (e₀.hom.app M)
    have hMate_eR : mate ≫ eR.hom.app ((P₁ ⋙ P₂).obj M) = adjP.unit.app M := by
      have hu := congrArg (fun t => t.app M)
        (Adjunction.unit_leftAdjointUniq_hom (g.adj.ofNatIsoRight eR) adjP)
      change (g.adj.unit.app M ≫ eR.hom.app (g.L.obj M)) ≫ (R₂ ⋙ R₁).map (e₀.hom.app M) =
        adjP.unit.app M at hu
      rw [Category.assoc, ← eR.hom.naturality (e₀.hom.app M), ← Category.assoc] at hu
      simpa only [mate, Adjunction.homEquiv_unit] using hu
    let m : (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V) ⟶ M :=
      ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V) M).symm
        (yonedaEquiv.symm a)
    let φ₀ : uF.obj V ⟶ (P₁ ⋙ P₂).obj M := αIso.hom.app V ≫ (P₁ ⋙ P₂).map m
    have hφ : mate.hom.app (op V) a = φ₀ := by
      have hInj : Function.Injective ((eR.hom.app ((P₁ ⋙ P₂).obj M)).hom.app (op V)) := by
        intro f₁ f₂ hf
        have hid : ∀ f, ((eR.inv.app ((P₁ ⋙ P₂).obj M)).hom.app (op V))
            (((eR.hom.app ((P₁ ⋙ P₂).obj M)).hom.app (op V)) f) = f := fun f =>
          congrArg (fun k => k.hom.app (op V) f) (eR.hom_inv_id_app ((P₁ ⋙ P₂).obj M))
        rw [← hid f₁, ← hid f₂, hf]
      apply hInj
      have hL : (eR.hom.app ((P₁ ⋙ P₂).obj M)).hom.app (op V) (mate.hom.app (op V) a) =
          (adjP.unit.app M).hom.app (op V) a := by
        exact congrArg (fun k : M ⟶ (R₂ ⋙ R₁).obj ((P₁ ⋙ P₂).obj M) => k.hom.app (op V) a) hMate_eR
      have hR : (eR.hom.app ((P₁ ⋙ P₂).obj M)).hom.app (op V) φ₀ =
          (adjP.unit.app M).hom.app (op V) a := by
        change yonedaEquiv
            ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V)
              ((R₂ ⋙ R₁).obj ((P₁ ⋙ P₂).obj M))
              (adjP.homEquiv ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))
                ((P₁ ⋙ P₂).obj M)
                (αIso.inv.app V ≫ αIso.hom.app V ≫ (P₁ ⋙ P₂).map m))) = _
        rw [← Category.assoc, Iso.inv_hom_id_app]
        erw [Category.id_comp]
        have h1 : adjP.homEquiv ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))
            ((P₁ ⋙ P₂).obj M) ((P₁ ⋙ P₂).map m) = m ≫ adjP.unit.app M := by
          have hn := adjP.homEquiv_naturality_left
            (X' := (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))
            (X := M) (Y := (P₁ ⋙ P₂).obj M) m (𝟙 ((P₁ ⋙ P₂).obj M))
          rw [Category.comp_id] at hn
          rw [hn, Adjunction.homEquiv_unit, (R₂ ⋙ R₁).map_id]
          erw [Category.comp_id]
        rw [h1, (sheafificationAdjunction J (Type (u + 1))).homEquiv_naturality_right]
        dsimp only [m]
        rw [Equiv.apply_symm_apply]
        simp [yonedaEquiv]
      exact hL.trans hR.symm
    change (mate.hom.app (op V) a).hom.app (op W) s = _
    rw [hφ]
    have hSheaf : toSheafify J (yoneda.obj V) ≫ m.hom = yonedaEquiv.symm a := by
      have hm := ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V) M).apply_symm_apply
        (yonedaEquiv.symm a)
      exact hm
    have hφ₀_hom : φ₀.hom = β.hom.app V ≫ Functor.whiskerLeft H.op (yonedaEquiv.symm a) := by
      change (β.hom.app V ≫ Functor.whiskerLeft H.op (toSheafify J (yoneda.obj V))) ≫
          Functor.whiskerLeft H.op m.hom = _
      rw [Category.assoc, ← Functor.whiskerLeft_comp, hSheaf]
    have hEval := congrArg (fun t : (uF.obj V).obj ⟶ ((P₁ ⋙ P₂).obj M).obj => t.app (op W) s) hφ₀_hom
    exact hEval
  obtain ⟨e, hSections⟩ := hComparison
  refine ⟨e, hSections, ?_⟩
  let R_set := (sheafCompose J (forget CommRingCat.{u + 1})).obj R
  let S_set := (sheafCompose K (forget CommRingCat.{u + 1})).obj S
  apply (η.geometric.adj.homEquiv R_set S_set).injective
  have hYsheaf : Presheaf.IsSheaf J (structurePresheaf Y.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf Y)
  have hTsheaf : Presheaf.IsSheaf K (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf (ofAlgSpace Z.V))
  apply Sheaf.hom_ext
  ext V a_sheaf
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : globalFunctions V.unop.V.obj,
      ((isoSheafify J hYsheaf).hom.app V) a₀ = a_sheaf :=
    ⟨((isoSheafify J hYsheaf).inv.app V) a_sheaf,
      congrArg (fun f => f a_sheaf) (congrArg (fun t => t.app V) (isoSheafify J hYsheaf).inv_hom_id)⟩
  apply Sheaf.hom_ext
  ext W s
  have hLHS :
      (((η.geometric.adj.homEquiv R_set S_set)
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification η.geometric).hom.app R ≫
          (sheafCompose K (forget CommRingCat.{u + 1})).map η.structureMap)).hom.app V
        (((isoSheafify J hYsheaf).hom.app V) a₀)).hom.app W s =
      ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor)).app W
          (globalFunctionsMap s.1.hom a₀) := by
    have hMateLHS :
        ((η.geometric.adj.homEquiv R_set S_set)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification η.geometric).hom.app R ≫
            (sheafCompose K (forget CommRingCat.{u + 1})).map η.structureMap)).hom.app V =
        ((sheafCompose J (forget CommRingCat.{u + 1})).map
          (structureSheafRingMap x hY (algebraicSpace_isDeligneMumford Z.V))).hom.app V := by
      let : @BraidedCategory (Sheaf J (Type (u + 1))) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      let : @BraidedCategory (Sheaf K (Type (u + 1))) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      let : PreservesFiniteLimits η.geometric.L := η.geometric.preservesFiniteLimits
      let : PreservesLimitsOfSize.{0, 0} η.geometric.R := η.geometric.adj.rightAdjoint_preservesLimits
      let : PreservesFiniteProducts η.geometric.R := inferInstance
      let : η.geometric.L.Braided := Functor.Braided.ofChosenFiniteProducts η.geometric.L
      let : η.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts η.geometric.R
      let E₁ := Sheaf.sheafCommRingEquivCommRingObj J
      let E₂ := Sheaf.sheafCommRingEquivCommRingObj K
      let a := finiteProductCommRingObjectTransport.2.2.2.2
        (Sheaf J (Type (u + 1))) (Sheaf K (Type (u + 1)))
        η.geometric.L η.geometric.R η.geometric.adj
      have h1 :
          (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction η.geometric).homEquiv R S
            η.structureMap =
          structureSheafRingMap x hY (algebraicSpace_isDeligneMumford Z.V) :=
        Equiv.apply_symm_apply _ _
      let ψ' := E₂.symm.toAdjunction.homEquiv _ S η.structureMap
      have hψ' :
          ψ'.hom =
          (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification η.geometric).hom.app R ≫
            (sheafCompose K (forget CommRingCat.{u + 1})).map η.structureMap := by
        ext W' z
        rfl
      have ha :
          (a.1.homEquiv (E₁.functor.obj R) (E₂.functor.obj S) ψ').hom =
          η.geometric.adj.homEquiv R_set S_set ψ'.hom := by
        have hheq := a.2.1 (E₁.functor.obj R) (E₂.functor.obj S) ψ'
        have heq := eq_of_heq hheq
        rw [eqToHom_refl, Category.id_comp] at heq
        have hRX : (E₁.functor.obj R).X = R_set := by ext1; rfl
        have hSX : (E₂.functor.obj S).X = S_set := by ext1; rfl
        have hcong : ∀ {X₁ X₂ : Sheaf J (Type (u + 1))} {Y₁ Y₂ : Sheaf K (Type (u + 1))}
            (hX : X₁ = X₂) (hY' : Y₁ = Y₂)
            (f : η.geometric.L.obj X₁ ⟶ Y₁) (g : η.geometric.L.obj X₂ ⟶ Y₂),
            HEq f g →
            HEq (η.geometric.adj.homEquiv X₁ Y₁ f) (η.geometric.adj.homEquiv X₂ Y₂ g) := by
          rintro X _ Y _ rfl rfl f _ h
          cases eq_of_heq h
          rfl
        exact heq.trans (eq_of_heq (hcong hRX hSX ψ'.hom ψ'.hom HEq.rfl))
      have hE₁ :
          ((sheafCompose J (forget CommRingCat.{u + 1})).map
            ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction η.geometric).homEquiv R S
              η.structureMap)).hom.app V =
          (a.1.homEquiv (E₁.functor.obj R) (E₂.functor.obj S) ψ').hom.hom.app V := by
        ext z
        rfl
      rw [← h1, hE₁, ha, hψ']
    have hEval1 := congrArg (fun f => (f (((isoSheafify J hYsheaf).hom.app V) a₀)).hom.app W s) hMateLHS
    rw [hEval1]
    have hUnit :
        (((sheafCompose J (forget CommRingCat.{u + 1})).map
          (structureSheafRingMap x hY (algebraicSpace_isDeligneMumford Z.V))).hom.app V)
          (((isoSheafify J hYsheaf).hom.app V) a₀) =
        sectionwiseValue x hY (algebraicSpace_isDeligneMumford Z.V) V.unop a₀ := by
      change ((((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) CommRingCat.{u + 1}).homEquiv
          (structurePresheaf Y.toSchPseudofunctor)
          ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism x hY (algebraicSpace_isDeligneMumford Z.V))).obj
            (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)))
          (structureSheafRingMap x hY (algebraicSpace_isDeligneMumford Z.V))).app V) a₀ = _
      dsimp only [structureSheafRingMap]
      rw [Equiv.apply_symm_apply]
      rfl
    exact congrArg (fun f : ((sectionPairFunctor x hY (algebraicSpace_isDeligneMumford Z.V)).obj V.unop ⟶ S_set) =>
      f.hom.app W s) hUnit
  have hRHS :
      (((η.geometric.adj.homEquiv R_set S_set)
        (e.hom.app R_set ≫
          (sheafCompose K (forget CommRingCat.{u + 1})).map
            (normalChartSliceStructureIso hY Z).hom)).hom.app V
        (((isoSheafify J hYsheaf).hom.app V) a₀)).hom.app W s =
      ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor)).app W
          (globalFunctionsMap s.1.hom a₀) := by
    let ψ : F.obj ((J.overPullback (Type (u + 1)) Z).obj R_set) ⟶ S_set :=
        (sheafCompose K (forget CommRingCat.{u + 1})).map
          (normalChartSliceStructureIso hY Z).hom
    have hNat :
        (η.geometric.adj.homEquiv R_set S_set)
          ((e.hom.app R_set) ≫ ψ) =
        (η.geometric.adj.homEquiv R_set (F.obj ((J.overPullback (Type (u + 1)) Z).obj R_set))
          (e.hom.app R_set)) ≫ η.geometric.R.map ψ :=
      η.geometric.adj.homEquiv_naturality_right _ _
    rw [hNat]
    change ψ.hom.app W
      (((η.geometric.adj.homEquiv R_set _ (e.hom.app R_set)).hom.app V
        (((isoSheafify J hYsheaf).hom.app V) a₀)).hom.app W s) = _
    have hSec := hSections R_set V.unop W.unop (((isoSheafify J hYsheaf).hom.app V) a₀) s
    dsimp only at hSec
    rw [hSec]
    have hNatSheaf :
        R_set.obj.map (show sliceChartObj Z W.unop ⟶ V.unop from EtaleSiteHom.mk s.1 s.2.symm).op
          (((isoSheafify J hYsheaf).hom.app V) a₀) =
        ((isoSheafify J hYsheaf).hom.app (op (sliceChartObj Z W.unop)))
          (globalFunctionsMap s.1.hom a₀) := by
      have hn := (isoSheafify J hYsheaf).hom.naturality
        (show sliceChartObj Z W.unop ⟶ V.unop from EtaleSiteHom.mk s.1 s.2.symm).op
      exact (congrArg (fun f => f a₀) hn).symm
    rw [hNatSheaf]
    change ((isoSheafify K hTsheaf).hom.app W)
      (((isoSheafify J hYsheaf).inv.app (op (sliceChartObj Z W.unop)))
        (((isoSheafify J hYsheaf).hom.app (op (sliceChartObj Z W.unop)))
          (globalFunctionsMap s.1.hom a₀))) = _
    have hCancel :
        ((isoSheafify J hYsheaf).inv.app (op (sliceChartObj Z W.unop)))
          (((isoSheafify J hYsheaf).hom.app (op (sliceChartObj Z W.unop)))
            (globalFunctionsMap s.1.hom a₀)) =
        globalFunctionsMap s.1.hom a₀ :=
      congrArg (fun f => f (globalFunctionsMap s.1.hom a₀))
        (congrArg (fun t => t.app (op (sliceChartObj Z W.unop))) (isoSheafify J hYsheaf).hom_inv_id)
    rw [hCancel]
    rfl
  exact hLHS.trans hRHS.symm

end HodgeAtoms.Stack
