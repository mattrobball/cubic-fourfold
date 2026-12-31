module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_cube_projection
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_source
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_face
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.ringed_projection
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_cone_map
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CotangentLocal
open CochainComplex DerivedCategory
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B C : Sheaf J CommRingCat.{w}}
  (α : A ⟶ B) (β : B ⟶ C)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]

attribute [local irreducible] ringedInverseImage
attribute [local implicit_reducible] ringedToposMorphismOfRingMap RingedToposMorphism.id
set_option cleanup.letToHave false in
/-- Transfer of normalized projections gives a coherent cone map with both prescribed derived endpoints. -/
theorem coneSpecialization_coherentTransfer
    {D' : Type w} [SmallCategory D'] {J' : GrothendieckTopology D'}
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A' B' C' : Sheaf J' CommRingCat.{w}} (α' : A' ⟶ B') (β' : B' ⟶ C')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C'))]
    (g : RingedToposMorphism C C')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (b : (ringedInverseImage g.geometric).obj B ⟶ B')
    (ha : (ringedInverseImage g.geometric).map α ≫ b = a ≫ α')
    (hb : (ringedInverseImage g.geometric).map β ≫ g.structureMap = b ≫ β')
    (hs : Sheaf.IsLocallySurjective β) (hs' : Sheaf.IsLocallySurjective β') :
    let f : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B C' := ⟨g.geometric, b ≫ β'⟩
    let i := ringedToposMorphismOfRingMap β
    let j := ringedToposMorphismOfRingMap β'
    let hc : (ringedInverseImage g.geometric).map (α ≫ β) ≫ g.structureMap = a ≫ (α' ≫ β') := by
      rw [Functor.map_comp, Category.assoc, hb, ← Category.assoc, ha, Category.assoc]
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B' C' j).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' p).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (i.comp g)).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (f.comp j)).choose
    let L := cotangentCochainComplexOfSheafMap α
    let R := (modulePullback C C' g).mapHomologicalComplex (ComplexShape.up ℤ)
    let U := (modulePullback B C i).mapHomologicalComplex (ComplexShape.up ℤ)
    let d := ringedCotangentCompositionChainMap α β
    let d' := ringedCotangentCompositionChainMap α' β'
    let T := ringedToposTotalLeftPullback _ _ g
    let π := (coneSpecialization_ringedProjection α β hs).choose
    let π' := (coneSpecialization_ringedProjection α' β' hs').choose
    letI := isIso_pullbackCochainComparison_cotangent α i
    ∀ (η : Q ⋙ T ≅ R ⋙ Q), η.hom = ringedToposPullbackCochainComparison C C' g →
    ∃ (σ : RingedToposMorphism.Iso p (i.comp g)) (τ : RingedToposMorphism.Iso p (f.comp j)),
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm ∧
    τ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm ∧
    ∃ (u : Q.obj (R.obj (U.obj L)) ⟶ Q.obj ((Arrow.mk d').left))
      (v : Q.obj (R.obj ((Arrow.mk d).right)) ⟶ Q.obj ((Arrow.mk d').right))
      (c : Q.obj (mappingCone (R.map d)) ⟶ Q.obj (mappingCone d')),
      CoherentConeMap (R.map d) d' u v c ∧
      (η.app (U.obj L)).hom ≫ u =
        T.map (inv ((ringedToposPullbackCochainComparison B C i).app L)) ≫
        (ringedToposDerivedPullbackSquareIso i j f g ((ringedToposIsoSymm σ).trans τ)).inv.app (Q.obj L) ≫
        (ringedToposTotalLeftPullback B' C' j).map (ringedToposCotangentMap α α' f a ha) ≫
        (ringedToposPullbackCochainComparison B' C' j).app (cotangentCochainComplexOfSheafMap α') ∧
      (η.app ((Arrow.mk d).right)).hom ≫ v =
        ringedToposCotangentMap (α ≫ β) (α' ≫ β') g a hc ∧
      T.map π ≫ ringedToposCotangentMap β β' g b hb =
        (η.app (mappingCone d)).hom ≫
          Q.map (mappingCone.mapHomologicalComplexIso d (modulePullback C C' g)).hom ≫
          c ≫ π' := by
  refine fun η hη => ?_
  let := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
  let k := cotangentTowerBaseChangeIso (𝟙 B ≫ β) β (Iso.refl B) rfl
  let k' := cotangentTowerBaseChangeIso (𝟙 B' ≫ β') β' (Iso.refl B') rfl
  obtain ⟨σ,τ,hσ,hτ,top,eq⟩ := coneSpecialization_transferCubeProjection α β α' β' g a b ha hb
    _ η ((coneSpecialization_ringedProjection α β hs).choose ≫ k.inv)
      ((coneSpecialization_ringedProjection α' β' hs').choose ≫ k'.inv) (coneSpecialization_ringedProjection α β hs).choose_spec.1
      (coneSpecialization_ringedProjection α' β' hs').choose_spec.1
  have strict {D : Type (w+1)} [Category.{w} D] [Abelian D] [HasDerivedCategory.{w} D]
      {K L M N : CochainComplex D ℤ} {d : K ⟶ L} {e : M ⟶ N}
      {u : K ⟶ M} {v : L ⟶ N} (h : d ≫ v = u ≫ e) :
      CoherentConeMap d e (Q.map u) (Q.map v) (Q.map (mappingCone.map d e u v h)) := by
    rw [mappingCone.map_eq_mapOfHomotopy]
    exact .ofHomotopy _
  have coh := strict top
  refine ⟨σ,τ,hσ,hτ,_,_,_,coh,?_,?_,?_⟩
  · rw [Iso.app_hom, hη]
    exact coneSpecialization_transferSource α β α' β' g a b ha σ τ
  · rw [Iso.app_hom, hη, ringedToposCotangentMap_eq_transferMap]
    rfl
  · have face := coneSpecialization_transferFace (𝟙 B ≫ β) (𝟙 B' ≫ β') β β'
      (Iso.refl _) (Iso.refl _) rfl rfl g b b
      (by simpa only [Category.id_comp] using hb) hb (by simp)
    have finish {D D' : Type (w+1)} [Category.{w} D] [Category.{w} D']
        (T : D ⥤ D') {A B C : D} {M N X Y V : D'}
        (k : B ≅ C) (k' : X ≅ Y) (π : A ⟶ C) (π' : V ⟶ Y)
        (r : T.obj A ⟶ M) (s : M ⟶ N) (c : N ⟶ V) (b : T.obj C ⟶ Y)
        {L : D'} (j : T.obj B ⟶ L) (w : L ⟶ X)
        (eq : T.map (π ≫ k.inv) ≫ j ≫ w = r ≫ s ≫ c ≫ π' ≫ k'.inv)
        (face : T.map k.hom ≫ b = j ≫ w ≫ k'.hom) :
        T.map π ≫ b = r ≫ s ≫ c ≫ π' := by
      have h := congrArg (· ≫ k'.hom) eq
      simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id] at h
      rw [← h, ← face, Functor.map_comp, Category.assoc, ← Category.assoc (T.map k.inv),
        ← T.map_comp, Iso.inv_hom_id, T.map_id, Category.id_comp]
    have face' := face
    rw [← hη] at face'
    exact finish _ k k' _ _ _ _ _ _ _ _ eq face'
end HodgeAtoms.Stack
