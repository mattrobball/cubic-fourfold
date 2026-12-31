module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

/-- The inverse image of the induced étale geometric morphism of a representable étale chart
computes, on sheaves of types, as precomposition with the composite of the slice-chart functor
to the slice over the chart object and the forgetful functor. -/
@[blueprint "stack_projective_bundle_etale_chart_slice_inverse_image_restriction"]
theorem chartEtaleSliceInverseImageRestriction {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    letI := sliceChartDense hY Z
    Nonempty ((inducedEtaleGeometricMorphism x hY (schemeStack_isDeligneMumford T)).L ≅
      ((Over.forget Z).sheafPushforwardContinuous (Type (u + 1))
          ((etaleTopology Y.toSchPseudofunctor).over Z)
          (etaleTopology Y.toSchPseudofunctor)) ⋙
        (sliceChartFunctor hY Z).sheafPushforwardContinuous (Type (u + 1))
          (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
          ((etaleTopology Y.toSchPseudofunctor).over Z)) := by
  intro Z
  let hT := schemeStack_isDeligneMumford T
  let J := etaleTopology Y.toSchPseudofunctor
  let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
  let F := sliceChartFunctor hY Z
  let H := F ⋙ Over.forget Z
  let : F.IsDenseSubsite K (J.over Z) := sliceChartDense hY Z
  let : H.IsCocontinuous K J :=
    ⟨fun {W} S hS => F.cover_lift K (J.over Z) ((Over.forget Z).cover_lift (J.over Z) J hS)⟩
  let P₁ := (Over.forget Z).sheafPushforwardContinuous (Type (u + 1)) (J.over Z) J
  let P₂ := F.sheafPushforwardContinuous (Type (u + 1)) K (J.over Z)
  let R₁ := (Over.forget Z).sheafPushforwardCocontinuous (Type (u + 1)) (J.over Z) J
  let R₂ := F.sheafPushforwardCocontinuous (Type (u + 1)) K (J.over Z)
  let adj₁ : P₁ ⊣ R₁ := (Over.forget Z).sheafAdjunctionCocontinuous (Type (u + 1)) (J.over Z) J
  let adj₂ : P₂ ⊣ R₂ := F.sheafAdjunctionCocontinuous (Type (u + 1)) K (J.over Z)
  let adjP : P₁ ⋙ P₂ ⊣ R₂ ⋙ R₁ := adj₁.comp adj₂
  let g := inducedEtaleGeometricMorphism x hY hT
  let u := sectionPairFunctor x hY hT
  -- Step 1: Identify `sectionPairPresheaf x V` with `H.op ⋙ yoneda.obj V` naturally in `V`.
  have hα_chartMorph :
      ∀ {W' W : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor}
        (f : W' ⟶ W) (S : Scheme.{u}ᵒᵖ) (y : W'.V.obj.obj S),
        ((sliceChartMorphism hY Z f).α S y).hom = (x.app ⟨S⟩).toFunctor.map (f.α S y).hom := by
    intro W' W f S y
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (sliceChartMorphism hY Z f).iso ⟨S⟩)).hom.app (ULift.up (Discrete.mk y)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  let βComp (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
      (u.obj V).obj ≅ H.op ⋙ yoneda.obj V :=
    NatIso.ofComponents
      (fun W =>
        Equiv.toIso
          { toFun := fun s => EtaleSiteHom.mk s.1 s.2.symm
            invFun := fun k => ⟨k.φ, k.iso.symm⟩
            left_inv := fun s => by cases s; rfl
            right_inv := fun k => by cases k; rfl })
      (fun {W W'} f => by
        ext ⟨φ, η⟩
        let s' := (sectionPairPresheaf x V hY hT).map f ⟨φ, η⟩
        refine EtaleSiteHom.ext_α rfl (fun S y => heq_of_eq ?_)
        have hLHS :
            (EtaleSiteHom.α (EtaleSiteHom.mk s'.1 s'.2.symm) S y).hom =
            (x.app ⟨S⟩).toFunctor.map (f.unop.α S y).hom ≫
              (η.inv.as.app ⟨S⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app S y))) := by
          change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            s'.2.symm ⟨S⟩)).hom.app (ULift.up (Discrete.mk y)) = _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          rfl
        let k : sliceChartObj Z W.unop ⟶ V := EtaleSiteHom.mk φ η.symm
        have hRHS :
            (EtaleSiteHom.α (H.map f.unop ≫ k) S y).hom =
            (x.app ⟨S⟩).toFunctor.map (f.unop.α S y).hom ≫
              (η.inv.as.app ⟨S⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app S y))) := by
          have hc : (EtaleSiteHom.α (H.map f.unop ≫ k) S y).hom =
              ((sliceChartMorphism hY Z f.unop).α S y).hom ≫
                (k.α S (f.unop.φ.hom.app S y)).hom := by
            change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (H.map f.unop ≫ k).iso ⟨S⟩)).hom.app
                (ULift.up (Discrete.mk y)) = _
            rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
            rfl
          erw [hc, hα_chartMorph]
          congr 1
          change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η.symm ⟨S⟩)).hom.app
            (ULift.up (Discrete.mk (f.unop.φ.hom.app S y))) = _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          rfl
        exact hLHS.trans hRHS.symm)
  let β : u ⋙ sheafToPresheaf K (Type (u + 1)) ≅
      yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj H.op :=
    NatIso.ofComponents βComp (fun {V V'} h => by
      ext W ⟨φ, η⟩
      let s' := ((u.map h).hom.app W) ⟨φ, η⟩
      refine EtaleSiteHom.ext_α rfl (fun S y => heq_of_eq ?_)
      have hLHS :
          (EtaleSiteHom.α (EtaleSiteHom.mk s'.1 s'.2.symm) S y).hom =
          (η.inv.as.app ⟨S⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
            (h.α S (φ.hom.app S y)).hom := by
        change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          s'.2.symm ⟨S⟩)).hom.app (ULift.up (Discrete.mk y)) = _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        rfl
      have hRHS :
          (EtaleSiteHom.α (EtaleSiteHom.mk φ η.symm ≫ h) S y).hom =
          (η.inv.as.app ⟨S⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
            (h.α S (φ.hom.app S y)).hom := by
        have hc : (EtaleSiteHom.α (EtaleSiteHom.mk φ η.symm ≫ h) S y).hom =
            (EtaleSiteHom.α (EtaleSiteHom.mk φ η.symm) S y).hom ≫
              (h.α S (φ.hom.app S y)).hom := by
          change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (EtaleSiteHom.mk φ η.symm ≫ h).iso ⟨S⟩)).hom.app
              (ULift.up (Discrete.mk y)) = _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          rfl
        rw [hc]
        congr 1
        change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η.symm ⟨S⟩)).hom.app
          (ULift.up (Discrete.mk y)) = _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        rfl
      exact hLHS.trans hRHS.symm)
  -- Step 2: Upgrade `β` via `toSheafify J` to `α : u ≅ yoneda ⋙ presheafToSheaf J ⋙ P₁ ⋙ P₂`.
  let αHom : u ⟶ yoneda ⋙ presheafToSheaf J (Type (u + 1)) ⋙ P₁ ⋙ P₂ :=
    { app := fun V =>
        ObjectProperty.homMk
          ((β.hom.app V) ≫ Functor.whiskerLeft H.op (toSheafify J (yoneda.obj V)))
      naturality := fun {V V'} h => by
        apply ObjectProperty.hom_ext
        have hβ := β.hom.naturality h
        have hS := toSheafify_naturality J (yoneda.map h)
        change (u.map h).hom ≫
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
  let α : u ≅ yoneda ⋙ presheafToSheaf J (Type (u + 1)) ⋙ P₁ ⋙ P₂ := asIso αHom
  -- Step 3: Build `g.R ≅ R₂ ⋙ R₁` from `α`, and conclude `g.L ≅ P₁ ⋙ P₂` by uniqueness of left adjoints.
  let eR_val_comp (G : Sheaf K (Type (u + 1))) :
      (g.R.obj G).obj ≅ ((R₂ ⋙ R₁).obj G).obj :=
    NatIso.ofComponents
      (fun V =>
        Equiv.toIso
          ((Iso.homFromEquiv (α.app V.unop)).trans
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
                (α.inv.app W.unop ≫ u.map f.unop ≫ φ))) =
          ((R₂ ⋙ R₁).obj G).obj.map f
            (yonedaEquiv
              ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V.unop)
                ((R₂ ⋙ R₁).obj G)
                (adjP.homEquiv ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V.unop)) G
                  (α.inv.app V.unop ≫ φ))))
        have hnat := α.inv.naturality f.unop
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
                (α.inv.app V.unop ≫ φ ≫ ψ))) =
          ((R₂ ⋙ R₁).map ψ).hom.app V
            (yonedaEquiv
              ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V.unop)
                ((R₂ ⋙ R₁).obj G₁)
                (adjP.homEquiv ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V.unop)) G₁
                  (α.inv.app V.unop ≫ φ))))
        erw [← Category.assoc, adjP.homEquiv_naturality_right,
          (sheafificationAdjunction J (Type (u + 1))).homEquiv_naturality_right]
        rfl)
  exact ⟨Adjunction.leftAdjointUniq (g.adj.ofNatIsoRight eR) adjP⟩

end HodgeAtoms.Stack
