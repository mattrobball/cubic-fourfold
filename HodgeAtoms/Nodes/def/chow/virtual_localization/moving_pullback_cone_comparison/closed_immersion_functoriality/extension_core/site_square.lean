module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.composition_square
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_site
public section

namespace HodgeAtoms.Stack
open CotangentLocal

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f.geometric).obj R)))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f'.geometric).obj R')))]
open CategoryTheory.Sheaf.RingedToposMorphism
attribute [local irreducible] ringedInverseImage
attribute [local implicit_reducible] ringedToposMorphismOfRingMap RingedToposMorphism.id
theorem coneSpecialization_siteSquare
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf J' CommRingCat.{w}}
    (φ : A ⟶ R) (φ' : A' ⟶ R') (c : (ringedInverseImage h.geometric).obj A ⟶ A')
    (hc : (ringedInverseImage h.geometric).map φ ≫ h.structureMap = c ≫ φ')
    {P : Sheaf K CommRingCat.{w}} {P' : Sheaf K' CommRingCat.{w}}
    (s : P ⟶ S) (s' : P' ⟶ S')
    (k : (ringedInverseImage f.geometric).obj A ≅ P)
    (k' : (ringedInverseImage f'.geometric).obj A' ≅ P')
    (hk : k.hom ≫ s = (ringedInverseImage f.geometric).map φ ≫ f.structureMap)
    (hk' : k'.hom ≫ s' = (ringedInverseImage f'.geometric).map φ' ≫ f'.structureMap)
    (t : (ringedInverseImage g.geometric).obj P ⟶ P')
    (ht : (ringedInverseImage g.geometric).map s ≫ g.structureMap = t ≫ s')
    (hs : Sheaf.IsLocallySurjective f.structureMap) (hs' : Sheaf.IsLocallySurjective f'.structureMap) :
    let b := (RingedToposMorphism.squareBaseRingMap f f' h g e).1
    let α := (ringedInverseImage f.geometric).map φ
    let α' := (ringedInverseImage f'.geometric).map φ'
    let d := (inverseImageCompositionComparison f.geometric g.geometric).inv.app A ≫
      (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison h.geometric f'.geometric).hom.app A ≫
      (ringedInverseImage f'.geometric).map c
    let l := ringedCotangentCompositionChainMap α f.structureMap
    let l' := ringedCotangentCompositionChainMap α' f'.structureMap
    let j := cotangentTowerBaseChangeIso (α ≫ f.structureMap) s k hk
    let j' := cotangentTowerBaseChangeIso (α' ≫ f'.structureMap) s' k' hk'
    let π := (coneSpecialization_ringedProjection α f.structureMap hs).choose
    let π' := (coneSpecialization_ringedProjection α' f'.structureMap hs').choose
    let T := ringedToposTotalLeftPullback S S' g
    let F := modulePullback S S' g
    letI := (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose
    let U := F.mapHomologicalComplex (ComplexShape.up ℤ)
    d ≫ k'.hom = (ringedInverseImage g.geometric).map k.hom ≫ t →
    ∀ (η : DerivedCategory.Q ⋙ T ≅ U ⋙ DerivedCategory.Q),
    η.hom = ringedToposPullbackCochainComparison S S' g →
    ∃ u v w, CoherentConeMap (U.map l) l' u v w ∧
      T.map (coneSpecialization_compositionIso f φ).choose.hom ≫ (η.app (Arrow.mk l).left).hom ≫ u =
        (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≫
        (ringedToposTotalLeftPullback R' S' f').map (ringedToposCotangentMap φ φ' h c hc) ≫
        (coneSpecialization_compositionIso f' φ').choose.hom ∧
      T.map j.inv ≫ (η.app (Arrow.mk l).right).hom ≫ v =
        ringedToposCotangentMap s s' g t ht ≫ j'.inv ∧
      T.map π ≫ ringedToposCotangentMap f.structureMap f'.structureMap g b
        (squareBaseRingMap f f' h g e).property =
        (η.app (CochainComplex.mappingCone l)).hom ≫
        DerivedCategory.Q.map (CochainComplex.mappingCone.mapHomologicalComplexIso l F).hom ≫ w ≫ π' := by
  intro b α α' d l l' j j' π π' T F U he η hη
  have hd : (ringedInverseImage g.geometric).map α ≫ b = d ≫ α' := by
    let r := (inverseImageCompositionComparison f.geometric g.geometric).symm ≪≫
      inverseImageTwoMorphismComparison e.toGeometricIso ≪≫
      inverseImageCompositionComparison h.geometric f'.geometric
    have hb : b = r.hom.app R ≫ (ringedInverseImage f'.geometric).map h.structureMap := by
      unfold b
      rw [squareBaseRingMap_val]
      simp only [r, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc]
      exact congrArg ((inverseImageCompositionComparison f.geometric g.geometric).inv.app R ≫ ·)
        (Category.assoc ((inverseImageTwoMorphismComparison e.toGeometricIso).hom.app R)
          ((inverseImageCompositionComparison h.geometric f'.geometric).hom.app R)
          ((ringedInverseImage f'.geometric).map h.structureMap)).symm
    have ha : d = r.hom.app A ≫ (ringedInverseImage f'.geometric).map c := by
      simp only [d,r,Iso.trans_hom,NatTrans.comp_app,Iso.symm_hom,Category.assoc]
      exact congrArg ((inverseImageCompositionComparison f.geometric g.geometric).inv.app A ≫ ·)
        (Category.assoc ((inverseImageTwoMorphismComparison e.toGeometricIso).hom.app A)
          ((inverseImageCompositionComparison h.geometric f'.geometric).hom.app A)
          ((ringedInverseImage f'.geometric).map c)).symm
    rw [hb,ha,← Category.assoc, show (ringedInverseImage g.geometric).map α ≫ r.hom.app R =
        r.hom.app A ≫ (ringedInverseImage f'.geometric).map ((ringedInverseImage h.geometric).map φ) from
          r.hom.naturality φ,Category.assoc,← Functor.map_comp,hc,Functor.map_comp,Category.assoc]
  have hb := (squareBaseRingMap f f' h g e).property
  obtain ⟨σ,ρ,hσ,hρ,u,v,w,hw,hu,hv,hp⟩ := coneSpecialization_coherentTransfer α f.structureMap α'
    f'.structureMap g d b hd hb hs hs' η hη
  refine ⟨u,v,w,hw,?_,?_,hp⟩
  · exact (congrArg (fun m => T.map (coneSpecialization_compositionIso f φ).choose.hom ≫ m) hu).trans
      (coneSpecialization_compositionSquare f f' h g e φ φ' c hc hd σ ρ hσ hρ)
  · have ha : (ringedInverseImage g.geometric).map (α ≫ f.structureMap) ≫ g.structureMap =
        d ≫ α' ≫ f'.structureMap := by
      rw [Functor.map_comp,Category.assoc,hb,← Category.assoc,hd,Category.assoc]
    have hh := coneSpecialization_transferFace (α ≫ f.structureMap) (α' ≫ f'.structureMap)
      s s' k k' hk hk' g d t ha ht he.symm
    have hh' : T.map j.hom ≫ ringedToposCotangentMap s s' g t ht =
        ringedToposCotangentMap _ _ g d ha ≫ j'.hom := by
      rw [ringedToposCotangentMap_eq_transferMap _ _ g d ha]
      erw [Category.assoc]
      exact hh
    rw [hv,← cancel_mono j'.hom,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
      ← hh',← Category.assoc,← T.map_comp,Iso.inv_hom_id,T.map_id,Category.id_comp]
end HodgeAtoms.Stack
