module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.complex_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringMapTransfers
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_unit
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CotangentLocal
universe w

attribute [local irreducible] ringedInverseImage
attribute [local implicit_reducible] RingedToposMorphism.id
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the base ring on a fixed site commutes at chain level with
transfer of a polynomial cotangent resolution across a morphism of ringed topoi. -/
theorem coneSpecialization_transferNaturality
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} {A' P' S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (s : A ⟶ R) (s' : A' ⟶ S) (r : P ⟶ R) (r' : P' ⟶ S)
    (k : A ⟶ P) (k' : A' ⟶ P') (hk : s = k ≫ r) (hk' : s' = k' ≫ r')
    (p : RingedToposMorphism R S)
    (a : (ringedInverseImage p.geometric).obj A ⟶ A')
    (b : (ringedInverseImage p.geometric).obj P ⟶ P')
    (ha : (ringedInverseImage p.geometric).map s ≫ p.structureMap = a ≫ s')
    (hb : (ringedInverseImage p.geometric).map r ≫ p.structureMap = b ≫ r')
    (e : a ≫ k' = (ringedInverseImage p.geometric).map k ≫ b) :
    let i := RingedToposMorphism.id R
    let j := RingedToposMorphism.id S
    letI := (modulePullback_preserves_kflat_and_quasi_iso R S p).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso R R i).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso S S j).choose
    let u := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ k
    let v := (RingedToposMorphism.inverseImageIdentityComparison K).hom.app A' ≫ k'
    let hu : (ringedInverseImage i.geometric).map s ≫ i.structureMap = u ≫ r := by
      dsimp only [u]
      rw [Category.assoc, ← hk]
      exact (RingedToposMorphism.inverseImageIdentityComparison J).hom.naturality s
    let hv : (ringedInverseImage j.geometric).map s' ≫ j.structureMap = v ≫ r' := by
      dsimp only [v]
      rw [Category.assoc, ← hk']
      exact (RingedToposMorphism.inverseImageIdentityComparison K).hom.naturality s'
    let l := (NatIso.mapHomologicalComplex (modulePullbackIdIso R) (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let m := (NatIso.mapHomologicalComplex (modulePullbackIdIso S) (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    cotangentTransferComplexMap s s' p a ha ≫
      (m.inv.app (cotangentCochainComplexOfSheafMap s') ≫ cotangentTransferComplexMap s' r' j v hv) =
    ((modulePullback R S p).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (l.inv.app (cotangentCochainComplexOfSheafMap s) ≫ cotangentTransferComplexMap s r i u hu) ≫
      cotangentTransferComplexMap r r' p b hb := by
  intro i j u v hu hv l m
  let := (modulePullback_preserves_kflat_and_quasi_iso R S p).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso R R i).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso S S j).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso R S (i.comp p)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso R S (p.comp j)).choose
  let σ : RingedToposMorphism.Iso p (i.comp p) :=
    ⟨RingedToposMorphism.geometricIsoFromInverseImage (f := p.geometric)
      (g := GeometricMorphism.comp (GeometricMorphism.id J) p.geometric)
      (Functor.leftUnitor p.geometric.L).symm, (ringMapSquareUnit p.geometric p.structureMap).1.symm⟩
  let τ : RingedToposMorphism.Iso p (p.comp j) :=
    ⟨RingedToposMorphism.geometricIsoFromInverseImage (f := p.geometric)
      (g := GeometricMorphism.comp p.geometric (GeometricMorphism.id K))
      (Functor.rightUnitor p.geometric.L).symm, (ringMapSquareUnit p.geometric p.structureMap).2.symm⟩
  have hunit := coneSpecialization_pullbackUnit p σ τ rfl rfl
  let L := cotangentCochainComplexOfSheafMap s
  let F := (modulePullback R S p).mapHomologicalComplex (ComplexShape.up ℤ)
  let c := (ringedInverseImage p.geometric).map k ≫ b
  have hc : (ringedInverseImage p.geometric).map s ≫ p.structureMap = c ≫ r' := by
    rw [ha, hk', ← Category.assoc, e]
  have hl := cotangentTransferComplexMap_comp (σP := σ) (a₁ := u) (a₂ := b)
    (aComp := c) (by
      dsimp only [u, c]
      rw [Functor.map_comp, Category.assoc]
      exact (ringMapSquareUnit p.geometric ((ringedInverseImage p.geometric).map k ≫ b)).1)
    hu hb hc
  have hr := cotangentTransferComplexMap_comp (σP := τ) (a₁ := a) (a₂ := v)
    (aComp := c) (by
      dsimp only [v, c]
      rw [← e]
      have h := congrArg (fun f => f ≫ k') (ringMapSquareUnit p.geometric a).2
      simpa only [Category.assoc] using! h)
    ha hv hc
  let rL := Functor.mapHomologicalComplexCompIso
    ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i p)).symm (ComplexShape.up ℤ)
  let rR := Functor.mapHomologicalComplexCompIso
    ((modulePullbackTwoIso τ).trans (modulePullbackCompIso p j)).symm (ComplexShape.up ℤ)
  have ee := coneSpecialization_complexUnit (modulePullback R S p) (modulePullbackIdIso R)
    (modulePullbackIdIso S) ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i p))
    ((modulePullbackTwoIso τ).trans (modulePullbackCompIso p j)) hunit L
  have cancelUnits {U V : Type (w+1)} [Category.{w} U] [Category.{w} V]
      {I : U ⥤ U} {J : V ⥤ V} (G : U ⥤ V)
      (l : I ≅ 𝟭 U) (m : J ≅ 𝟭 V) (x : I ⋙ G ≅ G) (y : G ⋙ J ≅ G)
      {X Z : U} {Y W : V}
      (a : G.obj X ⟶ Y) (b : G.obj Z ⟶ W) (u : I.obj X ⟶ Z) (v : J.obj Y ⟶ W)
      (t : G.obj X ⟶ W)
      (h : G.map (l.inv.app X) = x.inv.app X ∧ m.inv.app (G.obj X) = y.inv.app X)
      (hx : G.map u ≫ b = x.hom.app X ≫ t) (hy : J.map a ≫ v = y.hom.app X ≫ t) :
      a ≫ m.inv.app Y ≫ v = G.map (l.inv.app X ≫ u) ≫ b := by
    have hn := m.inv.naturality a
    rw [Functor.id_map] at hn
    rw [Functor.map_comp, Category.assoc, hx, ← Category.assoc, hn, Category.assoc, hy,
      h.1, h.2, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]
  exact cancelUnits F l m rL rR (cotangentTransferComplexMap s s' p a ha)    (cotangentTransferComplexMap r r' p b hb) (cotangentTransferComplexMap s r i u hu)    (cotangentTransferComplexMap s' r' j v hv) (cotangentTransferComplexMap s r' p c hc) ee hl hr

end HodgeAtoms.Stack
