module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_eta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_eta_point_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_eta_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.ringedEtaCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api

/-! # The cells comparing a projection of Čech diagrams with reindexing

For diagrams `π = j ≫ τ`, the inverse-image map from `π` to the reindexing
morphism followed by `j`, its compatibility with the structure maps, and the
square it forms with the pasted base-change cell. -/

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

universe u w

namespace HodgeAtoms.Stack

/-- The pasted cell equation for plain functors. -/
theorem ringedToposReindex_functor_cell {T B T1 B1 Tm Bm : Type*} [Category T] [Category B] [Category T1]
    [Category B1] [Category Tm] [Category Bm]
    (F : T ⥤ B) (F1 : T1 ⥤ B1) (Fm : Tm ⥤ Bm) (RD τD : B ⥤ B1) (RE τE : T ⥤ T1)
    (jS : B1 ⥤ Bm) (jB : T1 ⥤ Tm) (π : B ⥤ Bm) (κ : T ⥤ Tm)
    (dπ : F ⋙ π ≅ κ ⋙ Fm) (δ₁ : F ⋙ τD ≅ τE ⋙ F1) (δ₂ : F1 ⋙ jS ≅ jB ⋙ Fm)
    (c : F ⋙ RD ≅ RE ⋙ F1) (σP : π ≅ τD ⋙ jS) (σQ : κ ≅ τE ⋙ jB)
    (ηD : τD ⟶ RD) (ηE : τE ⟶ RE)
    (hC : Functor.whiskerLeft F ηD ≫ c.hom = δ₁.hom ≫ Functor.whiskerRight ηE F1)
    (hp : dπ = Functor.isoWhiskerLeft F σP ≪≫ (Functor.associator F τD jS).symm ≪≫
      Functor.isoWhiskerRight δ₁ jS ≪≫ Functor.associator τE F1 jS ≪≫
      Functor.isoWhiskerLeft τE δ₂ ≪≫ (Functor.associator τE jB Fm).symm ≪≫
      Functor.isoWhiskerRight σQ.symm Fm) :
    dπ.hom ≫ Functor.whiskerRight (σQ.hom ≫ Functor.whiskerRight ηE jB) Fm =
      Functor.whiskerLeft F (σP.hom ≫ Functor.whiskerRight ηD jS) ≫
        ((Functor.associator F RD jS).symm ≪≫ Functor.isoWhiskerRight c jS ≪≫
          Functor.associator RE F1 jS ≪≫ Functor.isoWhiskerLeft RE δ₂ ≪≫
          (Functor.associator RE jB Fm).symm).hom := by
  subst hp
  ext X
  have h := congrArg (fun t => jS.map (t.app X)) hC
  have hn := δ₂.hom.naturality (ηE.app X)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.map_comp, Functor.comp_map] at h hn
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.map_comp, Category.id_comp,
    Category.assoc, Functor.comp_obj]
  have e : Fm.map (σQ.inv.app X) ≫ Fm.map (σQ.hom.app X) = 𝟙 _ := by
    rw [← Fm.map_comp, Iso.inv_hom_id_app, Fm.map_id]
  rw [reassoc_of% e, reassoc_of% h, reassoc_of% hn]
  exact congrArg (fun t => σP.hom.app (F.obj X) ≫ jS.map (δ₁.hom.app X) ≫ δ₂.hom.app (τE.obj X) ≫ t)
    (Category.comp_id _).symm

variable {CT CB CT1 CB1 CTm CBm : Type w} [SmallCategory CT] [SmallCategory CB]
  [SmallCategory CT1] [SmallCategory CB1] [SmallCategory CTm] [SmallCategory CBm]
  {JT : GrothendieckTopology CT} {JB : GrothendieckTopology CB}
  {JT1 : GrothendieckTopology CT1} {JB1 : GrothendieckTopology CB1}
  {JTm : GrothendieckTopology CTm} {JBm : GrothendieckTopology CBm}
  {T : Sheaf JT CommRingCat.{w}} {B : Sheaf JB CommRingCat.{w}}
  {T1 : Sheaf JT1 CommRingCat.{w}} {B1 : Sheaf JB1 CommRingCat.{w}}
  {Tm : Sheaf JTm CommRingCat.{w}} {Bm : Sheaf JBm CommRingCat.{w}}

/-- The square cell of the composites `S = RD ≫ jS`, `S_T = RE ≫ jB`. -/
def ringedToposPastedSquare {F : RingedToposMorphism T B} {F1 : RingedToposMorphism T1 B1}
    {Fm : RingedToposMorphism Tm Bm} {RD : RingedToposMorphism B B1}
    {RE : RingedToposMorphism T T1} {jS : RingedToposMorphism B1 Bm}
    {jB : RingedToposMorphism T1 Tm}
    (c : RingedToposMorphism.Iso (F.comp RD) (RE.comp F1))
    (δ₂ : RingedToposMorphism.Iso (F1.comp jS) (jB.comp Fm)) :
    RingedToposMorphism.Iso (F.comp (RD.comp jS)) ((RE.comp jB).comp Fm) :=
  (HodgeAtoms.Stack.ringedToposIsoSymm (RingedToposMorphism.associator F RD jS)).trans
    ((HodgeAtoms.Stack.ringedToposCompWhiskerFirstIso c jS).trans
      ((RingedToposMorphism.associator RE F1 jS).trans
        ((HodgeAtoms.Stack.ringedToposCompWhiskerSecondIso RE δ₂).trans
          (HodgeAtoms.Stack.ringedToposIsoSymm (RingedToposMorphism.associator RE jB Fm)))))

/-- The inverse-image part of the associator is the functor associator. -/
theorem ringedToposAssociator_alpha (f : RingedToposMorphism T B) (g : RingedToposMorphism B B1)
    (h : RingedToposMorphism B1 Bm) :
    (RingedToposMorphism.associator f g h).toGeometricIso.alpha =
      Functor.associator f.geometric.L g.geometric.L h.geometric.L :=
  (RingedToposMorphism.geometricIsoFromInverseImage_projections
    (f := GeometricMorphism.comp (GeometricMorphism.comp f.geometric g.geometric) h.geometric)
    (g := GeometricMorphism.comp f.geometric (GeometricMorphism.comp g.geometric h.geometric))
    (Functor.associator f.geometric.L g.geometric.L h.geometric.L)).1

/-- The two composite comparisons form a square with the pasted cell, given the
square of the first factors and the chart-cell pasting. -/
theorem ringedToposPastedSquare_hsq (F : RingedToposMorphism T B) (F1 : RingedToposMorphism T1 B1)
    (Fm : RingedToposMorphism Tm Bm) (RD τD : RingedToposMorphism B B1)
    (RE τE : RingedToposMorphism T T1) (jS : RingedToposMorphism B1 Bm)
    (jB : RingedToposMorphism T1 Tm) (π : RingedToposMorphism B Bm) (κ : RingedToposMorphism T Tm)
    (dπ : RingedToposMorphism.Iso (F.comp π) (κ.comp Fm))
    (δ₁ : RingedToposMorphism.Iso (F.comp τD) (τE.comp F1))
    (δ₂ : RingedToposMorphism.Iso (F1.comp jS) (jB.comp Fm))
    (c : RingedToposMorphism.Iso (F.comp RD) (RE.comp F1))
    (σP : RingedToposMorphism.Iso π (τD.comp jS)) (σQ : RingedToposMorphism.Iso κ (τE.comp jB))
    (ηD : τD.geometric.L ⟶ RD.geometric.L) (ηE : τE.geometric.L ⟶ RE.geometric.L)
    (hC : Functor.whiskerLeft F.geometric.L ηD ≫ c.toGeometricIso.alpha.hom =
      δ₁.toGeometricIso.alpha.hom ≫ Functor.whiskerRight ηE F1.geometric.L)
    (hp : HodgeAtoms.Stack.RingedToposChartCellPastes dπ δ₁ δ₂ σP σQ) :
    dπ.toGeometricIso.alpha.hom ≫ Functor.whiskerRight
        (show κ.geometric.L ⟶ (RE.comp jB).geometric.L from
          σQ.toGeometricIso.alpha.hom ≫ Functor.whiskerRight ηE jB.geometric.L) Fm.geometric.L =
      Functor.whiskerLeft F.geometric.L
        (show π.geometric.L ⟶ (RD.comp jS).geometric.L from
          σP.toGeometricIso.alpha.hom ≫ Functor.whiskerRight ηD jS.geometric.L) ≫
        (ringedToposPastedSquare c δ₂).toGeometricIso.alpha.hom := by
  have hS : (ringedToposPastedSquare c δ₂).toGeometricIso.alpha =
      ((Functor.associator F.geometric.L RD.geometric.L jS.geometric.L).symm ≪≫
        Functor.isoWhiskerRight c.toGeometricIso.alpha jS.geometric.L ≪≫
        Functor.associator RE.geometric.L F1.geometric.L jS.geometric.L ≪≫
        Functor.isoWhiskerLeft RE.geometric.L δ₂.toGeometricIso.alpha ≪≫
        (Functor.associator RE.geometric.L jB.geometric.L Fm.geometric.L).symm) := by
    rw [ringedToposPastedSquare, RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
      RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
      HodgeAtoms.Stack.ringedToposIsoSymm_alpha, HodgeAtoms.Stack.ringedToposIsoSymm_alpha,
      HodgeAtoms.Stack.ringedToposCompWhiskerFirstIso_alpha,
      HodgeAtoms.Stack.ringedToposCompWhiskerSecondIso_alpha,
      ringedToposAssociator_alpha, ringedToposAssociator_alpha,
      ringedToposAssociator_alpha]
    rfl
  rw [hS]
  exact ringedToposReindex_functor_cell F.geometric.L F1.geometric.L Fm.geometric.L RD.geometric.L τD.geometric.L
    RE.geometric.L τE.geometric.L jS.geometric.L jB.geometric.L π.geometric.L κ.geometric.L
    dπ.toGeometricIso.alpha δ₁.toGeometricIso.alpha δ₂.toGeometricIso.alpha
    c.toGeometricIso.alpha σP.toGeometricIso.alpha σQ.toGeometricIso.alpha ηD ηE hC
    ((HodgeAtoms.Stack.ringedToposChartCellPastes_iff _ _ _ _ _).1 hp)


open SimplicialSpaceEtaleSite

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- The map of inverse images from `π = j ≫ τ` to the reindexing morphism followed by `j`:
the factorization comparison followed by the comparison of the vertex inclusion. -/
def reindexCounitEta (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    {D Dm : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (θ : 𝟭 SemiSimplexCategory ⟶ G)
    (τ : G.op ⋙ D ⟶ D) (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op)
    (j : Dm ⟶ G.op ⋙ D) (π : Dm ⟶ D)
    (σP : RingedToposMorphism.Iso (Ringed π) ((Ringed τ).comp (Ringed j))) :
    (Ringed π).geometric.L ⟶
      ((simplicialSpaceEtaleSiteReindexRinged G D).comp (Ringed j)).geometric.L :=
  σP.toGeometricIso.alpha.hom ≫
    (show ((Ringed τ).comp (Ringed j)).geometric.L ⟶
        ((simplicialSpaceEtaleSiteReindexRinged G D).comp (Ringed j)).geometric.L from
      Functor.whiskerRight (reindexEtaNatTrans G D θ τ hτ) (Ringed j).geometric.L)

/-- The defining composite of `reindexCounitEta`. -/
theorem reindexCounitEta_def (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    {D Dm : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (θ : 𝟭 SemiSimplexCategory ⟶ G)
    (τ : G.op ⋙ D ⟶ D) (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op)
    (j : Dm ⟶ G.op ⋙ D) (π : Dm ⟶ D)
    (σP : RingedToposMorphism.Iso (Ringed π) ((Ringed τ).comp (Ringed j))) :
    reindexCounitEta G θ τ hτ j π σP =
      σP.toGeometricIso.alpha.hom ≫
        (show ((Ringed τ).comp (Ringed j)).geometric.L ⟶
            ((simplicialSpaceEtaleSiteReindexRinged G D).comp (Ringed j)).geometric.L from
          Functor.whiskerRight (reindexEtaNatTrans G D θ τ hτ) (Ringed j).geometric.L) := by
  rfl

/-- `reindexCounitEta` is compatible with the structure maps. -/
theorem reindexCounitEta_ringCompat (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    {D Dm : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (θ : 𝟭 SemiSimplexCategory ⟶ G)
    (τ : G.op ⋙ D ⟶ D) (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op)
    (j : Dm ⟶ G.op ⋙ D) (π : Dm ⟶ D)
    (σP : RingedToposMorphism.Iso (Ringed π) ((Ringed τ).comp (Ringed j))) :
    (sheafCompose (topology D) (forget CommRingCat.{u + 1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction
            ((simplicialSpaceEtaleSiteReindexRinged G D).comp (Ringed j)).geometric).homEquiv _ _
          ((simplicialSpaceEtaleSiteReindexRinged G D).comp (Ringed j)).structureMap) ≫
      (conjugateEquiv
          ((simplicialSpaceEtaleSiteReindexRinged G D).comp (Ringed j)).geometric.adj
          (Ringed π).geometric.adj (reindexCounitEta G θ τ hτ j π σP)).app
        ((sheafCompose (topology Dm) (forget CommRingCat.{u + 1})).obj
          (SimplicialSpaceEtaleSite.structureSheaf Dm)) =
      (sheafCompose (topology D) (forget CommRingCat.{u + 1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction (Ringed π).geometric).homEquiv _ _
          (Ringed π).structureMap) := by
  rw [reindexCounitEta_def]
  exact ringedEtaCompat_comp _ _ (ringedEtaCompat_iso_hom σP)
    (ringedEtaCompat_whiskerRight (Ringed τ) (simplicialSpaceEtaleSiteReindexRinged G D)
      (Ringed j) (reindexEtaNatTrans G D θ τ hτ)
      (reindexEtaNatTrans_ringCompat G D θ τ hτ))

set_option backward.isDefEq.respectTransparency false in
/-- The comparisons `reindexCounitEta` for the two sides of a square of Čech diagrams
form a square with the pasted base-change cell. -/
theorem reindexCounitEta_hsq (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (θ : 𝟭 SemiSimplexCategory ⟶ G)
    {DA EA Dm Sm : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (dn : DA ⟶ EA) (d : Dm ⟶ Sm)
    (τD : G.op ⋙ DA ⟶ DA) (τE : G.op ⋙ EA ⟶ EA)
    (hτD : ∀ n, τD.app n = DA.map (θ.app n.unop).op)
    (hτE : ∀ n, τE.app n = EA.map (θ.app n.unop).op)
    (jS : Dm ⟶ G.op ⋙ DA) (jB : Sm ⟶ G.op ⋙ EA)
    (hj : jS ≫ Functor.whiskerLeft G.op dn = d ≫ jB)
    (π : Dm ⟶ DA) (κ : Sm ⟶ EA) (hπ : π = jS ≫ τD) (hκ : κ = jB ≫ τE)
    (hd : π ≫ dn = d ≫ κ)
    (dπ : RingedToposMorphism.Iso ((Ringed dn).comp (Ringed π)) ((Ringed κ).comp (Ringed d)))
    (hdπ : dπ.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso dn π) (Type (u + 1)) _
          (topology EA) (topology DA) (topology Dm)
          (pullbackFunctor_isSiteMorphism dn).1 (pullbackFunctor_isSiteMorphism π).1
          (pullbackFunctor_isSiteMorphism (π ≫ dn)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) hd) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso κ d) (Type (u + 1)) _
          (topology EA) (topology Sm) (topology Dm)
          (pullbackFunctor_isSiteMorphism κ).1 (pullbackFunctor_isSiteMorphism d).1
          (pullbackFunctor_isSiteMorphism (d ≫ κ)).1).symm)
    (σP : RingedToposMorphism.Iso (Ringed π) ((Ringed τD).comp (Ringed jS)))
    (σQ : RingedToposMorphism.Iso (Ringed κ) ((Ringed τE).comp (Ringed jB)))
    (hσP : σP.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hπ) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso τD jS) (Type (u + 1)) _
          (topology DA) (topology (G.op ⋙ DA)) (topology Dm)
          (pullbackFunctor_isSiteMorphism τD).1 (pullbackFunctor_isSiteMorphism jS).1
          (pullbackFunctor_isSiteMorphism (jS ≫ τD)).1).symm)
    (hσQ : σQ.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hκ) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso τE jB) (Type (u + 1)) _
          (topology EA) (topology (G.op ⋙ EA)) (topology Sm)
          (pullbackFunctor_isSiteMorphism τE).1 (pullbackFunctor_isSiteMorphism jB).1
          (pullbackFunctor_isSiteMorphism (jB ≫ τE)).1).symm)
    (c : RingedToposMorphism.Iso
      ((Ringed dn).comp (simplicialSpaceEtaleSiteReindexRinged G DA))
      ((simplicialSpaceEtaleSiteReindexRinged G EA).comp
        (Ringed (Functor.whiskerLeft G.op dn))))
    (hc : c.toGeometricIso.beta = reindexRingedSquareBeta G dn)
    (δ₂ : RingedToposMorphism.Iso
      ((Ringed (Functor.whiskerLeft G.op dn)).comp (Ringed jS))
      ((Ringed jB).comp (Ringed d)))
    (hδ₂ : δ₂.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso (Functor.whiskerLeft G.op dn) jS) (Type (u + 1)) _
          (topology (G.op ⋙ EA)) (topology (G.op ⋙ DA)) (topology Dm)
          (pullbackFunctor_isSiteMorphism (Functor.whiskerLeft G.op dn)).1
          (pullbackFunctor_isSiteMorphism jS).1
          (pullbackFunctor_isSiteMorphism (jS ≫ Functor.whiskerLeft G.op dn)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) hj) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso jB d) (Type (u + 1)) _
          (topology (G.op ⋙ EA)) (topology Sm) (topology Dm)
          (pullbackFunctor_isSiteMorphism jB).1 (pullbackFunctor_isSiteMorphism d).1
          (pullbackFunctor_isSiteMorphism (d ≫ jB)).1).symm) :
    dπ.toGeometricIso.alpha.hom ≫
        Functor.whiskerRight (reindexCounitEta G θ τE hτE jB κ σQ) (Ringed d).geometric.L =
      Functor.whiskerLeft (Ringed dn).geometric.L (reindexCounitEta G θ τD hτD jS π σP) ≫
        (ringedToposPastedSquare c δ₂).toGeometricIso.alpha.hom := by
  have wτ : τD ≫ dn = Functor.whiskerLeft G.op dn ≫ τE := by
    refine NatTrans.ext (funext fun n => ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, hτD, hτE]
    exact dn.naturality _
  obtain ⟨δ₁, hδ₁⟩ := ringedToposMorphism_square_iso dn τD τE (Functor.whiskerLeft G.op dn) wτ
  have hC := reindexEtaNatTrans_square G θ dn τD τE hτD hτE wτ c hc δ₁ hδ₁
  have hp : HodgeAtoms.Stack.RingedToposChartCellPastes dπ δ₁ δ₂ σP σQ :=
    SimplicialSpaceEtaleSite.chartCellPastes_pinned_public
      dn (Functor.whiskerLeft G.op dn) d τD jS π τE jB κ hπ hκ wτ hj hd dπ δ₁ δ₂ σP σQ
      hdπ hδ₁ hδ₂ hσP hσQ
  rw [reindexCounitEta_def, reindexCounitEta_def]
  exact ringedToposPastedSquare_hsq (Ringed dn) (Ringed (Functor.whiskerLeft G.op dn))
    (Ringed d) (simplicialSpaceEtaleSiteReindexRinged G DA) (Ringed τD)
    (simplicialSpaceEtaleSiteReindexRinged G EA) (Ringed τE) (Ringed jS) (Ringed jB)
    (Ringed π) (Ringed κ) dπ δ₁ δ₂ c σP σQ (reindexEtaNatTrans G DA θ τD hτD)
    (reindexEtaNatTrans G EA θ τE hτE) hC hp

end HodgeAtoms.Stack
