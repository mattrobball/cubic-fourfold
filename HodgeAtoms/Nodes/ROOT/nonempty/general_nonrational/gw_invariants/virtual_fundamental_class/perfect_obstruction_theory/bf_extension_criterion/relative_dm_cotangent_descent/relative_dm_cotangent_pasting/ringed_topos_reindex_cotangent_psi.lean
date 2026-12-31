module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_counit_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_counit_base_change_of_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_eta_point_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso

/-! # The two projection composites agree through a reindexing morphism

For diagrams of algebraic spaces with two projections that factor through the
reindexed diagram, the composites of derived square isomorphism, augmentation
counit and cotangent base change for the two projections agree, as soon as the
two comparisons of augmentations with the reindexing morphism agree. -/

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open SimplicialSpaceEtaleSite

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
/-- The two projection composites of derived square isomorphism, augmentation
counit and cotangent base change agree when both projections factor through the
reindexed diagram and the two comparisons of augmentations agree. -/
theorem ringedToposReindexCotangentPsiEq
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (θ₁ θ₂ : 𝟭 SemiSimplexCategory ⟶ G)
    {DA EA Dm Sm : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (dn : DA ⟶ EA) (d : Dm ⟶ Sm)
    (τD₁ τD₂ : G.op ⋙ DA ⟶ DA) (τE₁ τE₂ : G.op ⋙ EA ⟶ EA)
    (hτD₁ : ∀ n, τD₁.app n = DA.map (θ₁.app n.unop).op)
    (hτD₂ : ∀ n, τD₂.app n = DA.map (θ₂.app n.unop).op)
    (hτE₁ : ∀ n, τE₁.app n = EA.map (θ₁.app n.unop).op)
    (hτE₂ : ∀ n, τE₂.app n = EA.map (θ₂.app n.unop).op)
    (jS : Dm ⟶ G.op ⋙ DA) (jB : Sm ⟶ G.op ⋙ EA)
    (hj : jS ≫ Functor.whiskerLeft G.op dn = d ≫ jB)
    (π₁ π₂ : Dm ⟶ DA) (κ₁ κ₂ : Sm ⟶ EA)
    (hπ₁ : π₁ = jS ≫ τD₁) (hπ₂ : π₂ = jS ≫ τD₂)
    (hκ₁ : κ₁ = jB ≫ τE₁) (hκ₂ : κ₂ = jB ≫ τE₂)
    (hd₁ : π₁ ≫ dn = d ≫ κ₁) (hd₂ : π₂ ≫ dn = d ≫ κ₂)
    (dπ₁ : RingedToposMorphism.Iso ((Ringed dn).comp (Ringed π₁)) ((Ringed κ₁).comp (Ringed d)))
    (dπ₂ : RingedToposMorphism.Iso ((Ringed dn).comp (Ringed π₂)) ((Ringed κ₂).comp (Ringed d)))
    (hdπ₁ : dπ₁.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso dn π₁) (Type (u + 1)) _
          (topology EA) (topology DA) (topology Dm)
          (pullbackFunctor_isSiteMorphism dn).1 (pullbackFunctor_isSiteMorphism π₁).1
          (pullbackFunctor_isSiteMorphism (π₁ ≫ dn)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) hd₁) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso κ₁ d) (Type (u + 1)) _
          (topology EA) (topology Sm) (topology Dm)
          (pullbackFunctor_isSiteMorphism κ₁).1 (pullbackFunctor_isSiteMorphism d).1
          (pullbackFunctor_isSiteMorphism (d ≫ κ₁)).1).symm)
    (hdπ₂ : dπ₂.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso dn π₂) (Type (u + 1)) _
          (topology EA) (topology DA) (topology Dm)
          (pullbackFunctor_isSiteMorphism dn).1 (pullbackFunctor_isSiteMorphism π₂).1
          (pullbackFunctor_isSiteMorphism (π₂ ≫ dn)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) hd₂) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso κ₂ d) (Type (u + 1)) _
          (topology EA) (topology Sm) (topology Dm)
          (pullbackFunctor_isSiteMorphism κ₂).1 (pullbackFunctor_isSiteMorphism d).1
          (pullbackFunctor_isSiteMorphism (d ≫ κ₂)).1).symm)
    (σ₁ : RingedToposMorphism.Iso (Ringed π₁) ((Ringed τD₁).comp (Ringed jS)))
    (σ₂ : RingedToposMorphism.Iso (Ringed π₂) ((Ringed τD₂).comp (Ringed jS)))
    (hσ₁ : σ₁.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hπ₁) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso τD₁ jS) (Type (u + 1)) _
          (topology DA) (topology (G.op ⋙ DA)) (topology Dm)
          (pullbackFunctor_isSiteMorphism τD₁).1 (pullbackFunctor_isSiteMorphism jS).1
          (pullbackFunctor_isSiteMorphism (jS ≫ τD₁)).1).symm)
    (hσ₂ : σ₂.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hπ₂) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso τD₂ jS) (Type (u + 1)) _
          (topology DA) (topology (G.op ⋙ DA)) (topology Dm)
          (pullbackFunctor_isSiteMorphism τD₂).1 (pullbackFunctor_isSiteMorphism jS).1
          (pullbackFunctor_isSiteMorphism (jS ≫ τD₂)).1).symm)
    {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u + 1}}
    (ε : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf DA))
    [(moduleDirectImage ε).Additive]
    (eπ₁ : RingedToposMorphism.Iso (ε.comp (Ringed π₁))
      ((RingedToposMorphism.id R).comp (ε.comp (Ringed π₁))))
    (eπ₂ : RingedToposMorphism.Iso (ε.comp (Ringed π₂))
      ((RingedToposMorphism.id R).comp (ε.comp (Ringed π₁))))
    (hcell : eπ₁.toGeometricIso.alpha.inv ≫
        Functor.whiskerLeft ε.geometric.L (reindexCounitEta G θ₁ τD₁ hτD₁ jS π₁ σ₁) =
      eπ₂.toGeometricIso.alpha.inv ≫
        Functor.whiskerLeft ε.geometric.L (reindexCounitEta G θ₂ τD₂ hτD₂ jS π₂ σ₂))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf DA)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf Dm)))] :
    (ringedToposDerivedPullbackSquareIso.{u + 1} ε (ε.comp (Ringed π₁))
        (RingedToposMorphism.id R) (Ringed π₁) eπ₁).hom.app
        ((unboundedTotalDirectImage ε).obj
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      (ringedToposTotalLeftPullback (SimplicialSpaceEtaleSite.structureSheaf DA)
          (SimplicialSpaceEtaleSite.structureSheaf Dm) (Ringed π₁)).map
        ((derivedPullbackDirectImageAdjunction.{u + 1} R
            (SimplicialSpaceEtaleSite.structureSheaf DA) ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      ringedToposCotangentBaseChange.{u + 1} (Ringed dn) (Ringed d) (Ringed κ₁)
        (Ringed π₁) dπ₁ =
    (ringedToposDerivedPullbackSquareIso.{u + 1} ε (ε.comp (Ringed π₁))
        (RingedToposMorphism.id R) (Ringed π₂) eπ₂).hom.app
        ((unboundedTotalDirectImage ε).obj
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      (ringedToposTotalLeftPullback (SimplicialSpaceEtaleSite.structureSheaf DA)
          (SimplicialSpaceEtaleSite.structureSheaf Dm) (Ringed π₂)).map
        ((derivedPullbackDirectImageAdjunction.{u + 1} R
            (SimplicialSpaceEtaleSite.structureSheaf DA) ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      ringedToposCotangentBaseChange.{u + 1} (Ringed dn) (Ringed d) (Ringed κ₂)
        (Ringed π₂) dπ₂ := by
  obtain ⟨ω₁, hω₁⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso _ _ κ₁ hκ₁
  obtain ⟨ω₂, hω₂⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso _ _ κ₂ hκ₂
  obtain ⟨c, hc⟩ := SimplicialSpaceEtaleSite.reindexRinged_square G dn
  obtain ⟨δ, hδ⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_square_iso _ _ _ _ hj
  have hs₁ := reindexCounitEta_hsq G θ₁ dn d τD₁ τE₁ hτD₁ hτE₁ jS jB hj π₁ κ₁ hπ₁ hκ₁ hd₁
    dπ₁ hdπ₁ σ₁ ω₁ hσ₁ hω₁ c hc δ hδ
  have hs₂ := reindexCounitEta_hsq G θ₂ dn d τD₂ τE₂ hτD₂ hτE₂ jS jB hj π₂ κ₂ hπ₂ hκ₂ hd₂
    dπ₂ hdπ₂ σ₂ ω₂ hσ₂ hω₂ c hc δ hδ
  have hηS₁ := reindexCounitEta_ringCompat G θ₁ τD₁ hτD₁ jS π₁ σ₁
  have hηS₂ := reindexCounitEta_ringCompat G θ₂ τD₂ hτD₂ jS π₂ σ₂
  have hηB₁ := reindexCounitEta_ringCompat G θ₁ τE₁ hτE₁ jB κ₁ ω₁
  have hηB₂ := reindexCounitEta_ringCompat G θ₂ τE₂ hτE₂ jB κ₂ ω₂
  exact ringedToposCotangentCounitBaseChange_psiEq_of_eta ε (ε.comp (Ringed π₁))
    (Ringed dn) (Ringed d) (Ringed π₁) (Ringed π₂)
    ((simplicialSpaceEtaleSiteReindexRinged G DA).comp (Ringed jS)) (Ringed κ₁) (Ringed κ₂)
    ((simplicialSpaceEtaleSiteReindexRinged G EA).comp (Ringed jB))
    eπ₁ eπ₂ dπ₁ dπ₂ (ringedToposPastedSquare c δ)
    (reindexCounitEta G θ₁ τD₁ hτD₁ jS π₁ σ₁) (reindexCounitEta G θ₂ τD₂ hτD₂ jS π₂ σ₂)
    hηS₁ hηS₂
    (fun p => cotangentPulledBackRingSections_squareBaseRingMap_of_cells (Ringed dn) (Ringed d)
      (Ringed π₁) ((simplicialSpaceEtaleSiteReindexRinged G DA).comp (Ringed jS)) (Ringed κ₁)
      ((simplicialSpaceEtaleSiteReindexRinged G EA).comp (Ringed jB)) dπ₁
      (ringedToposPastedSquare c δ) (reindexCounitEta G θ₁ τD₁ hτD₁ jS π₁ σ₁)
      (reindexCounitEta G θ₁ τE₁ hτE₁ jB κ₁ ω₁) hηB₁ hs₁ p)
    (fun p => cotangentPulledBackRingSections_conjugate_eq
      (g := (Ringed π₁).geometric)
      (g' := ((simplicialSpaceEtaleSiteReindexRinged G DA).comp (Ringed jS)).geometric)
      (reindexCounitEta G θ₁ τD₁ hτD₁ jS π₁ σ₁) (Ringed π₁).structureMap
      ((simplicialSpaceEtaleSiteReindexRinged G DA).comp (Ringed jS)).structureMap hηS₁ p)
    (fun p => cotangentPulledBackRingSections_squareBaseRingMap_of_cells (Ringed dn) (Ringed d)
      (Ringed π₂) ((simplicialSpaceEtaleSiteReindexRinged G DA).comp (Ringed jS)) (Ringed κ₂)
      ((simplicialSpaceEtaleSiteReindexRinged G EA).comp (Ringed jB)) dπ₂
      (ringedToposPastedSquare c δ) (reindexCounitEta G θ₂ τD₂ hτD₂ jS π₂ σ₂)
      (reindexCounitEta G θ₂ τE₂ hτE₂ jB κ₂ ω₂) hηB₂ hs₂ p)
    (fun p => cotangentPulledBackRingSections_conjugate_eq
      (g := (Ringed π₂).geometric)
      (g' := ((simplicialSpaceEtaleSiteReindexRinged G DA).comp (Ringed jS)).geometric)
      (reindexCounitEta G θ₂ τD₂ hτD₂ jS π₂ σ₂) (Ringed π₂).structureMap
      ((simplicialSpaceEtaleSiteReindexRinged G DA).comp (Ringed jS)).structureMap hηS₂ p)
    hcell

end HodgeAtoms.Stack
