module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSectionPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentBaseChangeChartCompat.degreeDeltaBeta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentBaseChangeChartCompat.degreeDeltaBetaEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentBaseChangeChartCompat.degreeDeltaBetaSections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- The direct-image mate of a ringed-topos isomorphism, evaluated through the
adjunctions, is its inverse-image inverse whiskered with the transpose. -/
private theorem degreeDeltaBetaBetaMate {C1 C2 : Type (u + 1)} [SmallCategory C1] [SmallCategory C2]
    {T1 : GrothendieckTopology C1} {T2 : GrothendieckTopology C2}
    {A1 : Sheaf T1 CommRingCat.{u + 1}} {A2 : Sheaf T2 CommRingCat.{u + 1}}
    {f g : Sheaf.RingedToposMorphism A1 A2} (Φ : Sheaf.RingedToposMorphism.Iso f g)
    (A0 : Sheaf T2 (Type (u + 1))) (X : Sheaf T1 (Type (u + 1)))
    (ψ : X ⟶ f.geometric.R.obj A0) :
    ((g.geometric.adj.homEquiv X A0).symm (ψ ≫ Φ.toGeometricIso.beta.hom.app A0)) =
      Φ.toGeometricIso.alpha.inv.app X ≫ ((f.geometric.adj.homEquiv X A0).symm ψ) := by
  apply ((g.geometric.adj.homEquiv X A0).injective)
  calc ((g.geometric.adj.homEquiv X A0)
        (((g.geometric.adj.homEquiv X A0).symm (ψ ≫ Φ.toGeometricIso.beta.hom.app A0)))
      = ψ ≫ Φ.toGeometricIso.beta.hom.app A0) := Equiv.apply_symm_apply _ _
    _ = ((f.geometric.adj.unit.app X ≫
          f.geometric.R.map ((f.geometric.adj.homEquiv X A0).symm ψ)) ≫
          Φ.toGeometricIso.beta.hom.app A0) :=
        congrArg (· ≫ Φ.toGeometricIso.beta.hom.app A0)
          ((Equiv.apply_symm_apply (f.geometric.adj.homEquiv X A0) ψ).symm.trans
            (Adjunction.homEquiv_apply _ _ _ _))
    _ = f.geometric.adj.unit.app X ≫
          (Φ.toGeometricIso.beta.hom.app (f.geometric.L.obj X) ≫
            g.geometric.R.map ((f.geometric.adj.homEquiv X A0).symm ψ)) := by
        rw [Category.assoc, NatTrans.naturality Φ.toGeometricIso.beta.hom]
    _ = f.geometric.adj.unit.app X ≫
          f.geometric.R.map (Φ.toGeometricIso.alpha.hom.app X) ≫
            Φ.toGeometricIso.beta.hom.app (g.geometric.L.obj X) ≫
            g.geometric.R.map (Φ.toGeometricIso.alpha.inv.app X) ≫
            g.geometric.R.map ((f.geometric.adj.homEquiv X A0).symm ψ) := by
        have hh : f.geometric.R.map (Φ.toGeometricIso.alpha.hom.app X) ≫
              f.geometric.R.map (Φ.toGeometricIso.alpha.inv.app X) = 𝟙 _ := by
          rw [← Functor.map_comp, Φ.toGeometricIso.alpha.hom_inv_id_app,
            CategoryTheory.Functor.map_id]
        exact (congrArg (fun z => f.geometric.adj.unit.app X ≫ z ≫
            Φ.toGeometricIso.beta.hom.app (f.geometric.L.obj X) ≫
            g.geometric.R.map ((f.geometric.adj.homEquiv X A0).symm ψ)) hh.symm).trans
          (congrArg (fun z => f.geometric.adj.unit.app X ≫
            f.geometric.R.map (Φ.toGeometricIso.alpha.hom.app X) ≫ z ≫
            g.geometric.R.map ((f.geometric.adj.homEquiv X A0).symm ψ))
            (NatTrans.naturality Φ.toGeometricIso.beta.hom (Φ.toGeometricIso.alpha.inv.app X)))
    _ = g.geometric.adj.unit.app X ≫
          g.geometric.R.map (Φ.toGeometricIso.alpha.inv.app X) ≫
          g.geometric.R.map ((f.geometric.adj.homEquiv X A0).symm ψ) := by
        have huc := NatTrans.congr_app Φ.toGeometricIso.unit_compat X
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at huc
        rw [← huc]
        simp only [Category.assoc]
    _ = (g.geometric.adj.homEquiv X A0)
          (Φ.toGeometricIso.alpha.inv.app X ≫ ((f.geometric.adj.homEquiv X A0).symm ψ)) := by
        rw [Adjunction.homEquiv_apply, Functor.map_comp]



set_option backward.isDefEq.respectTransparency false in
/-- The middle classify equality: whiskering the composite canonical pair by
the inverse two-cell gives restriction of the other composite canonical pair
along the chart map. -/
private theorem degreeDeltaBetaMid
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (d' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V)
    (hw : p ≫ d = d' ≫ q) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (V.obj n)).toSchPseudofunctor)
    (mδ : (SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W) ⟶
      (SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
    (hmδ : EtaleSiteHom.φ mδ ≫
        (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space p n
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)) ≫
          ObjectProperty.homMk (CategoryTheory.Limits.pullback.snd (p.app n).hom
            (((SimplicialSpaceEtaleSite.degreeInclusion U n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).obj.hom).hom)) ≫
        (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space d n W) ≫
          ObjectProperty.homMk (CategoryTheory.Limits.pullback.snd (d.app n).hom
            (((SimplicialSpaceEtaleSite.degreeInclusion V n).obj W).obj.hom).hom)) =
      (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space d' n
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)) ≫
        ObjectProperty.homMk (CategoryTheory.Limits.pullback.snd (d'.app n).hom
          (((SimplicialSpaceEtaleSite.degreeInclusion V' n).obj
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)).obj.hom).hom)) ≫
      (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space q n W) ≫
        ObjectProperty.homMk (CategoryTheory.Limits.pullback.snd (q.app n).hom
          (((SimplicialSpaceEtaleSite.degreeInclusion V n).obj W).obj.hom).hom))) :
    let hUn := algebraicSpace_isDeligneMumford (U.obj n)
    let hVn := algebraicSpace_isDeligneMumford (V.obj n)
    let hU'n := algebraicSpace_isDeligneMumford (U'.obj n)
    let hV'n := algebraicSpace_isDeligneMumford (V'.obj n)
    let dn : (ofAlgSpace (U.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (d.app n)
    let d'n : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V'.obj n)).toSchPseudofunctor := SpaceMap (d'.app n)
    let pn : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (U.obj n)).toSchPseudofunctor := SpaceMap (p.app n)
    let qn : (ofAlgSpace (V'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (q.app n)
    let f₁ : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := pn.vcomp dn
    let f₂ : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := d'n.vcomp qn
    let en : f₁ ≅ f₂ :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (p.app n).hom (d.app n).hom).symm ≪≫
      eqToIso (congrArg (fun k : U'.obj n ⟶ V.obj n => SpaceMap k)
        (congrArg (fun m : U' ⟶ V => m.app n) hw)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (d'.app n).hom (q.app n).hom
    ∀ (β₀ : sectionPairFunctor f₁ hVn hU'n ≅ sectionPairFunctor f₂ hVn hU'n),
      (∀ (V₁ : AlgebraicSpaceEtaleObject (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (W₁ : AlgebraicSpaceEtaleObject (ofAlgSpace (U'.obj n)).toSchPseudofunctor)
        (s : (sectionPairPresheaf f₁ V₁ hVn hU'n).obj (op W₁)),
          ((β₀.hom.app V₁).hom.app (op W₁)) s =
            ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W₁.v en⟩) →
      degreeDeltaBetaClassify
          (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor)
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
          ((sectionPairFunctor f₂ hVn hU'n).obj W)
          (etaleCompositeSectionPair qn d'n hVn hV'n hU'n W
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
            (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
            (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))) ≫
          β₀.inv.app W =
        (presheafToSheaf (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor)
            (Type (u + 1))).map
          (yoneda.map mδ) ≫
          degreeDeltaBetaClassify
            (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor)
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
            ((sectionPairFunctor f₁ hVn hU'n).obj W)
            (etaleCompositeSectionPair dn pn hVn hUn hU'n W
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
              (degreeDeltaBetaCanonicalPair (X := U) (Y := V) d n W)
              (degreeDeltaBetaCanonicalPair (X := U') (Y := U) p n
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))) := by
  intro hUn hVn hU'n hV'n dn d'n pn qn f₁ f₂ en β₀ hβ₀
  rw [← degreeDeltaBetaClassify_map, ← degreeDeltaBetaClassify_comp]
  congr 1
  apply spSectionPair_ext
  have hβfst : ((β₀.inv.app W).hom.app
        (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))
        (etaleCompositeSectionPair qn d'n hVn hV'n hU'n W
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
          (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
          (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))).1 =
      (etaleCompositeSectionPair qn d'n hVn hV'n hU'n W
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
        (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
        (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))).1 := by
    have h2 := hβ₀ W
      ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
      ((β₀.inv.app W).hom.app
        (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))
        (etaleCompositeSectionPair qn d'n hVn hV'n hU'n W
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
          (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
          (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))))
    have h3 : (β₀.hom.app W).hom.app
          (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))
          ((β₀.inv.app W).hom.app
            (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))
            (etaleCompositeSectionPair qn d'n hVn hV'n hU'n W
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
              (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
              (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))) =
        etaleCompositeSectionPair qn d'n hVn hV'n hU'n W
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
          (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
          (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)) := by
      calc (β₀.hom.app W).hom.app
            (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))
            ((β₀.inv.app W).hom.app
              (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))
              (etaleCompositeSectionPair qn d'n hVn hV'n hU'n W
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
                  ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
                (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
                (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
                  ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))))
          = ((β₀.inv.app W ≫ β₀.hom.app W).hom.app
              (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))
              (etaleCompositeSectionPair qn d'n hVn hV'n hU'n W
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
                  ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
                (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
                (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
                  ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))) := rfl
        _ = etaleCompositeSectionPair qn d'n hVn hV'n hU'n W
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
              (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
              (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)) := by
          rw [Iso.inv_hom_id_app]
          rfl
    rw [h3] at h2
    exact congrArg (fun s => s.1) h2.symm
  rw [hβfst, degreeDeltaBetaCompositeFst, degreeDeltaBetaCanonicalPair_fst,
    degreeDeltaBetaCanonicalPair_fst]
  erw [sectionPairPresheaf_map_fst, degreeDeltaBetaCompositeFst,
    degreeDeltaBetaCanonicalPair_fst, degreeDeltaBetaCanonicalPair_fst]
  exact hmδ.symm


set_option backward.isDefEq.respectTransparency false in
/-- The composite adjunction transpose pastes the two adjunction transposes. -/
private theorem degreeDeltaBetaCompAdj2
    {V V' U' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (q : V' ⟶ V) (d' : U' ⟶ V') (n : SemiSimplexCategoryᵒᵖ)
    (A0 : Sheaf (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (V.obj n)).toSchPseudofunctor) :
    let hVn := algebraicSpace_isDeligneMumford (V.obj n)
    let hV'n := algebraicSpace_isDeligneMumford (V'.obj n)
    let hU'n := algebraicSpace_isDeligneMumford (U'.obj n)
    let qn : (ofAlgSpace (V'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (q.app n)
    let d'n : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V'.obj n)).toSchPseudofunctor := SpaceMap (d'.app n)
    let rqn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism qn hVn hV'n
    let rd'n : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism d'n hV'n hU'n
    let yonW : Sheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)) :=
      (presheafToSheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj W)
    ∀ s : ((rqn.comp rd'n).geometric.R.obj A0).obj.obj (op W),
      ((rd'n.geometric.adj).homEquiv (rqn.geometric.L.obj yonW) A0).symm
          (((rqn.geometric.adj).homEquiv yonW (rd'n.geometric.R.obj A0)).symm
            (degreeDeltaBetaClassify
              (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
              (rqn.geometric.R.obj (rd'n.geometric.R.obj A0)) s)) =
        ((rqn.comp rd'n).geometric.adj.homEquiv yonW A0).symm
          (degreeDeltaBetaClassify
            (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
            ((rqn.comp rd'n).geometric.R.obj A0) s) := by
  intro hVn hV'n hU'n qn d'n rqn rd'n yonW s
  have hadj2 : (rqn.comp rd'n).geometric.adj =
      Adjunction.comp rqn.geometric.adj rd'n.geometric.adj := rfl
  apply ((rqn.comp rd'n).geometric.adj.homEquiv yonW A0).injective
  rw [Equiv.apply_symm_apply, hadj2, Adjunction.comp_homEquiv]
  dsimp only []
  erw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The composite adjunction transpose pastes the two adjunction transposes. -/
private theorem degreeDeltaBetaCompAdj1
    {U V U' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (p : U' ⟶ U) (n : SemiSimplexCategoryᵒᵖ)
    (A0 : Sheaf (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (V.obj n)).toSchPseudofunctor) :
    let hUn := algebraicSpace_isDeligneMumford (U.obj n)
    let hVn := algebraicSpace_isDeligneMumford (V.obj n)
    let hU'n := algebraicSpace_isDeligneMumford (U'.obj n)
    let dn : (ofAlgSpace (U.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (d.app n)
    let pn : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (U.obj n)).toSchPseudofunctor := SpaceMap (p.app n)
    let rdn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism dn hVn hUn
    let rpn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism pn hUn hU'n
    let yonW : Sheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)) :=
      (presheafToSheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj W)
    ∀ s : ((rdn.comp rpn).geometric.R.obj A0).obj.obj (op W),
      ((rpn.geometric.adj).homEquiv (rdn.geometric.L.obj yonW) A0).symm
          (((rdn.geometric.adj).homEquiv yonW (rpn.geometric.R.obj A0)).symm
            (degreeDeltaBetaClassify
              (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
              (rdn.geometric.R.obj (rpn.geometric.R.obj A0)) s)) =
        ((rdn.comp rpn).geometric.adj.homEquiv yonW A0).symm
          (degreeDeltaBetaClassify
            (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
            ((rdn.comp rpn).geometric.R.obj A0) s) := by
  intro hUn hVn hU'n dn pn rdn rpn yonW s
  have hadj1 : (rdn.comp rpn).geometric.adj =
      Adjunction.comp rdn.geometric.adj rpn.geometric.adj := rfl
  apply ((rdn.comp rpn).geometric.adj.homEquiv yonW A0).injective
  rw [Equiv.apply_symm_apply, hadj1, Adjunction.comp_homEquiv]
  dsimp only []
  erw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- The left composite section equivalence in terms of the direct-image mate
of the degreewise square cell. -/
private theorem degreeDeltaBetaL
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (d' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V) (n : SemiSimplexCategoryᵒᵖ)
    (A0 : Sheaf (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (V.obj n)).toSchPseudofunctor) :
    let hUn := algebraicSpace_isDeligneMumford (U.obj n)
    let hVn := algebraicSpace_isDeligneMumford (V.obj n)
    let hU'n := algebraicSpace_isDeligneMumford (U'.obj n)
    let hV'n := algebraicSpace_isDeligneMumford (V'.obj n)
    let dn : (ofAlgSpace (U.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (d.app n)
    let d'n : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V'.obj n)).toSchPseudofunctor := SpaceMap (d'.app n)
    let pn : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (U.obj n)).toSchPseudofunctor := SpaceMap (p.app n)
    let qn : (ofAlgSpace (V'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (q.app n)
    let rdn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism dn hVn hUn
    let rd'n : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism d'n hV'n hU'n
    let rpn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism pn hUn hU'n
    let rqn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism qn hVn hV'n
    let yonW : Sheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)) :=
      (presheafToSheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj W)
    ∀ (δn : Sheaf.RingedToposMorphism.Iso (rdn.comp rpn) (rqn.comp rd'n))
      (y : (rdn.geometric.R.obj (rpn.geometric.R.obj A0)).obj.obj (op W)),
      inducedEtaleR_equiv_degreePullback d' n A0
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
          (inducedEtaleR_equiv_degreePullback q n (rd'n.geometric.R.obj A0) W
            ((δn.toGeometricIso.beta.hom.app A0).hom.app (op W) y)) =
        yonedaEquiv ((sheafificationAdjunction
            (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
            (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))) A0
            ((((degreeDeltaBetaIso d' n
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)).inv ≫
              rd'n.geometric.L.map (degreeDeltaBetaIso q n W).inv) ≫
            δn.toGeometricIso.alpha.inv.app yonW) ≫
            ((rdn.comp rpn).geometric.adj.homEquiv yonW A0).symm
              (degreeDeltaBetaClassify
                (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
                ((rdn.comp rpn).geometric.R.obj A0) y))) := by
  intro hUn hVn hU'n hV'n dn d'n pn qn rdn rd'n rpn rqn yonW δn y
  let ψy : yonW ⟶ (rdn.comp rpn).geometric.R.obj A0 :=
    degreeDeltaBetaClassify (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
      ((rdn.comp rpn).geometric.R.obj A0) y
  have hmate := degreeDeltaBetaBetaMate δn A0 yonW ψy
  have hψδ : degreeDeltaBetaClassify (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
        ((rqn.comp rd'n).geometric.R.obj A0)
        ((δn.toGeometricIso.beta.hom.app A0).hom.app (op W) y) =
      ψy ≫ δn.toGeometricIso.beta.hom.app A0 :=
    degreeDeltaBetaClassify_comp _ _ _ _
  have hcomp2 := degreeDeltaBetaCompAdj2 q d' n A0 W
    ((δn.toGeometricIso.beta.hom.app A0).hom.app (op W) y)
  erw [degreeDeltaBetaEquiv d' n A0
    ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W) _,
    degreeDeltaBetaEquiv q n (rd'n.geometric.R.obj A0) W _,
    degreeDeltaBetaClassify_of_element, Adjunction.homEquiv_naturality_left_symm,
    hcomp2, hψδ, hmate]
  simp only [← Category.assoc]
  rfl


/-- The right composite section equivalence in terms of the composite
adjunction transpose. -/
private theorem degreeDeltaBetaR
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (p : U' ⟶ U) (d' : U' ⟶ V') (q : V' ⟶ V) (n : SemiSimplexCategoryᵒᵖ)
    (A0 : Sheaf (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (V.obj n)).toSchPseudofunctor)
    (mδ : (SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W) ⟶
      (SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)) :
    let hUn := algebraicSpace_isDeligneMumford (U.obj n)
    let hVn := algebraicSpace_isDeligneMumford (V.obj n)
    let hU'n := algebraicSpace_isDeligneMumford (U'.obj n)
    let dn : (ofAlgSpace (U.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (d.app n)
    let pn : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (U.obj n)).toSchPseudofunctor := SpaceMap (p.app n)
    let rdn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism dn hVn hUn
    let rpn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism pn hUn hU'n
    let yonW : Sheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)) :=
      (presheafToSheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj W)
    ∀ (y : ((rdn.comp rpn).geometric.R.obj A0).obj.obj (op W)),
      A0.obj.map mδ.op (inducedEtaleR_equiv_degreePullback p n A0
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)
          (inducedEtaleR_equiv_degreePullback d n (rpn.geometric.R.obj A0) W y)) =
        yonedaEquiv ((sheafificationAdjunction
            (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
            (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))) A0
            ((presheafToSheaf (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor)
                (Type (u + 1))).map (yoneda.map mδ) ≫
              (((degreeDeltaBetaIso p n
                  ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv ≫
                rpn.geometric.L.map (degreeDeltaBetaIso d n W).inv) ≫
                ((rdn.comp rpn).geometric.adj.homEquiv yonW A0).symm
                  (degreeDeltaBetaClassify
                    (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
                    ((rdn.comp rpn).geometric.R.obj A0) y)))) := by
  intro hUn hVn hU'n dn pn rdn rpn yonW y
  let ψy : yonW ⟶ (rdn.comp rpn).geometric.R.obj A0 :=
    degreeDeltaBetaClassify (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
      ((rdn.comp rpn).geometric.R.obj A0) y
  let φy : (rdn.comp rpn).geometric.L.obj yonW ⟶ A0 :=
    ((rdn.comp rpn).geometric.adj.homEquiv yonW A0).symm ψy
  have hcomp1 := degreeDeltaBetaCompAdj1 d p n A0 W y
  rw [degreeDeltaBetaEquiv p n A0
    ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W) _]
  erw [yonedaEquiv_naturality, Adjunction.homEquiv_naturality_left]
  congr 1
  congr 1
  have hc1 : degreeDeltaBetaClassify
        (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)
        (rpn.geometric.R.obj A0)
        (inducedEtaleR_equiv_degreePullback d n (rpn.geometric.R.obj A0) W y) =
      (degreeDeltaBetaIso d n W).inv ≫
        (((rdn.geometric.adj).homEquiv yonW (rpn.geometric.R.obj A0)).symm
          (degreeDeltaBetaClassify
            (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
            (rdn.geometric.R.obj (rpn.geometric.R.obj A0)) y)) := by
    rw [degreeDeltaBetaEquiv d n (rpn.geometric.R.obj A0) W y]
    exact degreeDeltaBetaClassify_of_element _ _ _ _
  have step1 : (degreeDeltaBetaIso p n ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv ≫ (((rpn.geometric.adj).homEquiv ((presheafToSheaf (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))) A0).symm (degreeDeltaBetaClassify (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor) ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W) (rpn.geometric.R.obj A0) (inducedEtaleR_equiv_degreePullback d n (rpn.geometric.R.obj A0) W y))) =
      (degreeDeltaBetaIso p n ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv ≫ (((rpn.geometric.adj).homEquiv ((presheafToSheaf (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))) A0).symm ((degreeDeltaBetaIso d n W).inv ≫ (((rdn.geometric.adj).homEquiv yonW (rpn.geometric.R.obj A0)).symm (degreeDeltaBetaClassify (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W (rdn.geometric.R.obj (rpn.geometric.R.obj A0)) y)))) := by
    rw [hc1]
  have step2 : (degreeDeltaBetaIso p n ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv ≫ (((rpn.geometric.adj).homEquiv ((presheafToSheaf (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))) A0).symm ((degreeDeltaBetaIso d n W).inv ≫ (((rdn.geometric.adj).homEquiv yonW (rpn.geometric.R.obj A0)).symm (degreeDeltaBetaClassify (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W (rdn.geometric.R.obj (rpn.geometric.R.obj A0)) y)))) =
      ((degreeDeltaBetaIso p n ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv ≫ rpn.geometric.L.map (degreeDeltaBetaIso d n W).inv) ≫ φy := by
    rw [Adjunction.homEquiv_naturality_left_symm]
    exact congrArg (fun t => (degreeDeltaBetaIso p n ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv ≫ rpn.geometric.L.map (degreeDeltaBetaIso d n W).inv ≫ t) hcomp1
  exact congrArg _ (step1.trans step2)

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise beta formula: the two composite section equivalences agree
under the degreewise square cell and restriction along the chart map `mδ`. -/
theorem degreeDeltaBetaMain
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (d' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V)
    (hw : p ≫ d = d' ≫ q) (n : SemiSimplexCategoryᵒᵖ)
    (A0 : Sheaf (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (V.obj n)).toSchPseudofunctor)
    (mδ : (SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W) ⟶
      (SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
    (hmδ : EtaleSiteHom.φ mδ ≫
        (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space p n
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)) ≫
          ObjectProperty.homMk (CategoryTheory.Limits.pullback.snd (p.app n).hom
            (((SimplicialSpaceEtaleSite.degreeInclusion U n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).obj.hom).hom)) ≫
        (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space d n W) ≫
          ObjectProperty.homMk (CategoryTheory.Limits.pullback.snd (d.app n).hom
            (((SimplicialSpaceEtaleSite.degreeInclusion V n).obj W).obj.hom).hom)) =
      (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space d' n
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)) ≫
        ObjectProperty.homMk (CategoryTheory.Limits.pullback.snd (d'.app n).hom
          (((SimplicialSpaceEtaleSite.degreeInclusion V' n).obj
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)).obj.hom).hom)) ≫
      (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space q n W) ≫
        ObjectProperty.homMk (CategoryTheory.Limits.pullback.snd (q.app n).hom
          (((SimplicialSpaceEtaleSite.degreeInclusion V n).obj W).obj.hom).hom))) :
    let hUn := algebraicSpace_isDeligneMumford (U.obj n)
    let hVn := algebraicSpace_isDeligneMumford (V.obj n)
    let hU'n := algebraicSpace_isDeligneMumford (U'.obj n)
    let hV'n := algebraicSpace_isDeligneMumford (V'.obj n)
    let dn : (ofAlgSpace (U.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (d.app n)
    let d'n : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V'.obj n)).toSchPseudofunctor := SpaceMap (d'.app n)
    let pn : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (U.obj n)).toSchPseudofunctor := SpaceMap (p.app n)
    let qn : (ofAlgSpace (V'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (q.app n)
    let f₁ : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := pn.vcomp dn
    let f₂ : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := d'n.vcomp qn
    let en : f₁ ≅ f₂ :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (p.app n).hom (d.app n).hom).symm ≪≫
      eqToIso (congrArg (fun k : U'.obj n ⟶ V.obj n => SpaceMap k)
        (congrArg (fun m : U' ⟶ V => m.app n) hw)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (d'.app n).hom (q.app n).hom
    let rdn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism dn hVn hUn
    let rd'n : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism d'n hV'n hU'n
    let rpn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism pn hUn hU'n
    let rqn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism qn hVn hV'n
    let s₁ := etaleRingedToposCompositionIso dn pn hVn hUn hU'n
    let s₂ := etaleRingedToposCompositionIso qn d'n hVn hV'n hU'n
    ∀ (δn : Sheaf.RingedToposMorphism.Iso (rdn.comp rpn) (rqn.comp rd'n)),
    ∀ (θ : Sheaf.RingedToposMorphism.Iso
          (inducedEtaleRingedToposMorphism f₁ hVn hU'n)
          (inducedEtaleRingedToposMorphism f₂ hVn hU'n))
        (β : sectionPairFunctor f₁ hVn hU'n ≅ sectionPairFunctor f₂ hVn hU'n),
      (∀ W₁ W₂ (s : (sectionPairPresheaf f₁ W₁ hVn hU'n).obj (op W₂)),
        ((β.hom.app W₁).hom.app (op W₂)) s =
          ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W₂.v en⟩) →
      θ.toGeometricIso.alpha = Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso β) →
      (∀ A : Sheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)),
        δn.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫ θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      ∀ (y : (rdn.geometric.R.obj (rpn.geometric.R.obj A0)).obj.obj (op W)),
        inducedEtaleR_equiv_degreePullback d' n A0
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
            (inducedEtaleR_equiv_degreePullback q n (rd'n.geometric.R.obj A0) W
              ((δn.toGeometricIso.beta.hom.app A0).hom.app (op W) y)) =
          A0.obj.map mδ.op (inducedEtaleR_equiv_degreePullback p n A0
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)
            (inducedEtaleR_equiv_degreePullback d n (rpn.geometric.R.obj A0) W y)) := by
  intro hUn hVn hU'n hV'n dn d'n pn qn f₁ f₂ en rdn rd'n rpn rqn s₁ s₂ δn θ β hβ hθ hδn y
  obtain ⟨β₀, hβ₀, hθ₀⟩ := etaleRingedToposTwoCellIso_toGeometricIso hVn hU'n en
  have hβeq : β = β₀ := by
    apply Iso.ext
    ext W₁ W₂ s
    exact (hβ W₁ W₂.unop s).trans (hβ₀ W₁ W₂.unop s).symm
  have hθeq : θ = etaleRingedToposTwoCellIso hVn hU'n en := by
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    rw [hθ, hβeq, hθ₀]
    exact (RingedToposMorphism.geometricIsoFromInverseImage_projections
      (f := (inducedEtaleRingedToposMorphism f₁ hVn hU'n).geometric)
      (g := (inducedEtaleRingedToposMorphism f₂ hVn hU'n).geometric)
      (Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso β₀))).1.symm
  let δ₀ := RingedToposMorphism.Iso.trans
    (RingedToposMorphism.Iso.trans (ringedToposIsoSymm s₁)
      (etaleRingedToposTwoCellIso hVn hU'n en)) s₂
  have hδeq : δn = δ₀ := by
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    apply Iso.ext
    apply NatTrans.ext
    funext A
    rw [hδn A]
    simp only [δ₀, RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    rw [hθeq]
    simp only [Category.assoc]
  let yonW : Sheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)) :=
    (presheafToSheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor)
      (Type (u + 1))).obj (yoneda.obj W)
  let ψy : yonW ⟶ (rdn.comp rpn).geometric.R.obj A0 :=
    degreeDeltaBetaClassify (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
      ((rdn.comp rpn).geometric.R.obj A0) y
  let φy : (rdn.comp rpn).geometric.L.obj yonW ⟶ A0 :=
    ((rdn.comp rpn).geometric.adj.homEquiv yonW A0).symm ψy
  have hmate := degreeDeltaBetaBetaMate δn A0 yonW ψy
  have hψδ : degreeDeltaBetaClassify (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) W
        ((rqn.comp rd'n).geometric.R.obj A0)
        ((δn.toGeometricIso.beta.hom.app A0).hom.app (op W) y) =
      ψy ≫ δn.toGeometricIso.beta.hom.app A0 :=
    degreeDeltaBetaClassify_comp _ _ _ _
  have hαinv : δn.toGeometricIso.alpha.inv.app yonW =
      s₂.toGeometricIso.alpha.inv.app yonW ≫
        (etaleRingedToposTwoCellIso hVn hU'n en).toGeometricIso.alpha.inv.app yonW ≫
        s₁.toGeometricIso.alpha.hom.app yonW := by
    rw [hδeq]
    simp only [δ₀, RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha,
      Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app]
  have hθinv : (etaleRingedToposTwoCellIso hVn hU'n en).toGeometricIso.alpha.inv.app yonW =
      (Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso β₀)).inv.app yonW := by
    have hproj := (RingedToposMorphism.geometricIsoFromInverseImage_projections
      (f := (inducedEtaleRingedToposMorphism f₁ hVn hU'n).geometric)
      (g := (inducedEtaleRingedToposMorphism f₂ hVn hU'n).geometric)
      (Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso β₀))).1
    rw [hθ₀, hproj]
  have hθtwo : sectionPairsToEtaleInverseImage hVn hU'n f₂ W ≫
        (etaleRingedToposTwoCellIso hVn hU'n en).toGeometricIso.alpha.inv.app yonW =
      β₀.inv.app W ≫ sectionPairsToEtaleInverseImage hVn hU'n f₁ W := by
    rw [← degreeDeltaBetaRepIso_inv_eq, ← degreeDeltaBetaRepIso_inv_eq, hθinv]
    exact degreeDeltaBetaEpiTwoCell f₁ f₂ hVn hU'n β₀ W
  have hinv2 := etaleCompositionGeometricInverseImageIso_inv_sections qn d'n hVn hV'n hU'n
    W ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
    ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
      ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
    (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
    (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
      ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
  dsimp only at hinv2
  have haq2 : ((sheafificationAdjunction
        (etaleTopology (ofAlgSpace (V'.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
        ((sectionPairFunctor (X := ofAlgSpace (V.obj n)) (X' := ofAlgSpace (V'.obj n))
            qn hVn hV'n).obj W)).symm
        (yonedaEquiv.symm (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)) =
      (degreeDeltaBetaSheafIso q n W).inv := by
    rw [← degreeDeltaBetaClassify_eq]
    exact degreeDeltaBetaClassifyCanonical q n W
  have had2 : ((sheafificationAdjunction
        (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))
        ((sectionPairFunctor (X := ofAlgSpace (V'.obj n)) (X' := ofAlgSpace (U'.obj n))
            d'n hV'n hU'n).obj
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))).symm
        (yonedaEquiv.symm (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))) =
      (degreeDeltaBetaSheafIso d' n
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)).inv := by
    rw [← degreeDeltaBetaClassify_eq]
    exact degreeDeltaBetaClassifyCanonical d' n _
  rw [haq2, had2, ← degreeDeltaBetaRepIso_inv_eq, ← degreeDeltaBetaRepIso_inv_eq,
    ← degreeDeltaBetaRepIso_inv_eq, ← degreeDeltaBetaIso_inv, ← degreeDeltaBetaIso_inv,
    ← etaleRingedToposCompositionIso_toGeometricIso_alpha,
    degreeDeltaBetaRepIso_inv_eq] at hinv2
  have hinv1 := etaleCompositionGeometricInverseImageIso_inv_sections dn pn hVn hUn hU'n
    W ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)
    ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
      ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
    (degreeDeltaBetaCanonicalPair (X := U) (Y := V) d n W)
    (degreeDeltaBetaCanonicalPair (X := U') (Y := U) p n
      ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
  dsimp only at hinv1
  have had1 : ((sheafificationAdjunction
        (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
        ((sectionPairFunctor (X := ofAlgSpace (V.obj n)) (X' := ofAlgSpace (U.obj n))
            dn hVn hUn).obj W)).symm
        (yonedaEquiv.symm (degreeDeltaBetaCanonicalPair (X := U) (Y := V) d n W)) =
      (degreeDeltaBetaSheafIso d n W).inv := by
    rw [← degreeDeltaBetaClassify_eq]
    exact degreeDeltaBetaClassifyCanonical d n W
  have hap1 : ((sheafificationAdjunction
        (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)))
        ((sectionPairFunctor (X := ofAlgSpace (U.obj n)) (X' := ofAlgSpace (U'.obj n))
            pn hUn hU'n).obj
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))).symm
        (yonedaEquiv.symm (degreeDeltaBetaCanonicalPair (X := U') (Y := U) p n
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))) =
      (degreeDeltaBetaSheafIso p n
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv := by
    rw [← degreeDeltaBetaClassify_eq]
    exact degreeDeltaBetaClassifyCanonical p n _
  rw [had1, hap1, ← degreeDeltaBetaRepIso_inv_eq, ← degreeDeltaBetaRepIso_inv_eq,
    ← degreeDeltaBetaRepIso_inv_eq, ← degreeDeltaBetaIso_inv, ← degreeDeltaBetaIso_inv,
    ← etaleRingedToposCompositionIso_toGeometricIso_alpha,
    degreeDeltaBetaRepIso_inv_eq] at hinv1
  have hinv1hom : (degreeDeltaBetaIso p n
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv ≫
      rpn.geometric.L.map (degreeDeltaBetaIso d n W).inv =
    ((sheafificationAdjunction
        (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)))
        ((sectionPairFunctor (pn.vcomp dn) hVn hU'n).obj W)).symm
        (yonedaEquiv.symm
          (etaleCompositeSectionPair dn pn hVn hUn hU'n W
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
            (degreeDeltaBetaCanonicalPair (X := U) (Y := V) d n W)
            (degreeDeltaBetaCanonicalPair (X := U') (Y := U) p n
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)))) ≫
      sectionPairsToEtaleInverseImage hVn hU'n f₁ W ≫
        s₁.toGeometricIso.alpha.hom.app yonW := by
    calc (degreeDeltaBetaIso p n
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv ≫
        rpn.geometric.L.map (degreeDeltaBetaIso d n W).inv
        = (((degreeDeltaBetaIso p n
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv ≫
          rpn.geometric.L.map (degreeDeltaBetaIso d n W).inv) ≫
          s₁.toGeometricIso.alpha.inv.app yonW) ≫
          s₁.toGeometricIso.alpha.hom.app yonW := by
          rw [Category.assoc, Iso.inv_hom_id_app]
          exact (Category.comp_id _).symm
        _ = (((sheafificationAdjunction
            (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
            (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)))
            ((sectionPairFunctor (pn.vcomp dn) hVn hU'n).obj W)).symm
          (yonedaEquiv.symm
            (etaleCompositeSectionPair dn pn hVn hUn hU'n W
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
              (degreeDeltaBetaCanonicalPair (X := U) (Y := V) d n W)
              (degreeDeltaBetaCanonicalPair (X := U') (Y := U) p n
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)))) ≫
        sectionPairsToEtaleInverseImage hVn hU'n f₁ W) ≫
        s₁.toGeometricIso.alpha.hom.app yonW :=
      congrArg (· ≫ s₁.toGeometricIso.alpha.hom.app yonW) hinv1
        _ = ((sheafificationAdjunction
            (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
            (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)))
            ((sectionPairFunctor (pn.vcomp dn) hVn hU'n).obj W)).symm
          (yonedaEquiv.symm
            (etaleCompositeSectionPair dn pn hVn hUn hU'n W
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
              (degreeDeltaBetaCanonicalPair (X := U) (Y := V) d n W)
              (degreeDeltaBetaCanonicalPair (X := U') (Y := U) p n
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)))) ≫
        sectionPairsToEtaleInverseImage hVn hU'n f₁ W ≫
        s₁.toGeometricIso.alpha.hom.app yonW :=
      Category.assoc _ _ _
  have hmid := degreeDeltaBetaMid d d' p q hw n W mδ hmδ β₀ hβ₀
  have hadj2 : (rqn.comp rd'n).geometric.adj =
      Adjunction.comp rqn.geometric.adj rd'n.geometric.adj := rfl
  have hadj1 : (rdn.comp rpn).geometric.adj =
      Adjunction.comp rdn.geometric.adj rpn.geometric.adj := rfl
  have hcomp2 := degreeDeltaBetaCompAdj2 q d' n A0 W
    ((δn.toGeometricIso.beta.hom.app A0).hom.app (op W) y)
  have hcomp1 := degreeDeltaBetaCompAdj1 d p n A0 W y
  have hL := degreeDeltaBetaL d d' p q n A0 W δn y
  have hR := degreeDeltaBetaR d p d' q n A0 W mδ y
  have hEqMid : (((degreeDeltaBetaIso d' n
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)).inv ≫
            rd'n.geometric.L.map (degreeDeltaBetaIso q n W).inv) ≫
          δn.toGeometricIso.alpha.inv.app yonW) =
      (presheafToSheaf (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor)
          (Type (u + 1))).map (yoneda.map mδ) ≫
        ((degreeDeltaBetaIso p n
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)).inv ≫
          rpn.geometric.L.map (degreeDeltaBetaIso d n W).inv) := by
    rw [hαinv, ← Category.assoc, ← Category.assoc]
    erw [hinv2]
    rw [Category.assoc, Category.assoc,
      ← Category.assoc _ ((etaleRingedToposTwoCellIso hVn hU'n en).toGeometricIso.alpha.inv.app yonW)
        (s₁.toGeometricIso.alpha.hom.app yonW), hθtwo]
    simp only [← Category.assoc]
    have hmid2 : (((sheafificationAdjunction
            (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
            (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))
            ((sectionPairFunctor (d'n.vcomp qn) hVn hU'n).obj W)).symm
          (yonedaEquiv.symm
            (etaleCompositeSectionPair qn d'n hVn hV'n hU'n W
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d' n).obj
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W))
              (degreeDeltaBetaCanonicalPair (X := V') (Y := V) q n W)
              (degreeDeltaBetaCanonicalPair (X := U') (Y := V') d' n
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor q n).obj W)))) ≫
          β₀.inv.app W =
        (presheafToSheaf (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor)
            (Type (u + 1))).map
          (yoneda.map mδ) ≫
          ((sheafificationAdjunction
            (etaleTopology (ofAlgSpace (U'.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
            (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)))
            ((sectionPairFunctor (pn.vcomp dn) hVn hU'n).obj W)).symm
            (yonedaEquiv.symm
              (etaleCompositeSectionPair dn pn hVn hUn hU'n W
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W)
                ((SimplicialSpaceEtaleSite.degreePullbackFunctor p n).obj
                  ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))
                (degreeDeltaBetaCanonicalPair (X := U) (Y := V) d n W)
                (degreeDeltaBetaCanonicalPair (X := U') (Y := U) p n
                  ((SimplicialSpaceEtaleSite.degreePullbackFunctor d n).obj W))))) := by
      rw [← degreeDeltaBetaClassify_eq, ← degreeDeltaBetaClassify_eq]
      exact hmid
    rw [hmid2]
    simp only [Category.assoc, ← hinv1hom]
  rw [hL, hR]
  congr 2
  rw [← Category.assoc, hEqMid, Category.assoc]

end HodgeAtoms.Stack
