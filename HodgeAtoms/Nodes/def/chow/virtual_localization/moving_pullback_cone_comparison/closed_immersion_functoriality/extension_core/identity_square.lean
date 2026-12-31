module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.transferSquare.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringMapUnit
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B C : Sheaf J CommRingCat.{w}}
  (α : A ⟶ B) (β : B ⟶ C)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]

attribute [local irreducible] ringedInverseImage
attribute [local implicit_reducible] ringedToposMorphismOfRingMap RingedToposMorphism.id
set_option backward.isDefEq.respectTransparency false in
/-- The composition map for a tower commutes strictly with transfer from
its first ring to the middle ring, after removing identity pullbacks. -/
theorem coneSpecialization_identitySquare :
    let f := RingedToposMorphism.id B
    let g := RingedToposMorphism.id C
    let i := ringedToposMorphismOfRingMap β
    let u := RingedToposMorphism.inverseImageIdentityComparison J
    let a := u.hom.app A ≫ α
    let ha : (ringedInverseImage f.geometric).map α ≫ f.structureMap = a ≫ 𝟙 B := by
      rw [Category.comp_id]; exact u.hom.naturality α
    let hb : (ringedInverseImage g.geometric).map (α ≫ β) ≫ g.structureMap = a ≫ (𝟙 B ≫ β) := by
      rw [Category.id_comp, show a = u.hom.app A ≫ α from rfl, Category.assoc]; exact u.hom.naturality (α ≫ β)
    letI := (modulePullback_preserves_kflat_and_quasi_iso B B f).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C C g).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
    let E := (NatIso.mapHomologicalComplex (modulePullbackIdIso B) (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let G := (NatIso.mapHomologicalComplex (modulePullbackIdIso C) (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let x := E.inv.app (cotangentCochainComplexOfSheafMap α) ≫
      cotangentTransferComplexMap α (𝟙 B) f a ha
    let y := G.inv.app (cotangentCochainComplexOfSheafMap (α ≫ β)) ≫
      cotangentTransferComplexMap (α ≫ β) (𝟙 B ≫ β) g a hb
    ringedCotangentCompositionChainMap α β ≫ y =
      ((modulePullback B C i).mapHomologicalComplex (ComplexShape.up ℤ)).map x ≫
        ringedCotangentCompositionChainMap (𝟙 B) β := by
  intro f g i u a ha hb
  let := (modulePullback_preserves_kflat_and_quasi_iso B B f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso C C g).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
  intro E G x y
  let σ := ringedToposIsoSymm (RingedToposMorphism.rightUnitor i)
  let τ := ringedToposIsoSymm (RingedToposMorphism.leftUnitor i)
  have hi : (ringedInverseImage i.geometric).map α ≫ i.structureMap = u.hom.app A ≫ (α ≫ β) :=
    (reassoc_of% u.hom.naturality α) β
  have hj : (ringedInverseImage i.geometric).map (𝟙 B) ≫ i.structureMap = u.hom.app B ≫ (𝟙 B ≫ β) :=
    (reassoc_of% u.hom.naturality (𝟙 B)) β
  have hc : (ringedInverseImage i.geometric).map α ≫ i.structureMap = a ≫ (𝟙 B ≫ β) := by
    rw [hi, Category.id_comp]; exact (Category.assoc _ _ _).symm
  have h := ringedCotangentCompositionChainMap_square α β (𝟙 B) β f g i a a a ha hb hc hi hj σ τ
    (by
      have hα : (RingedToposMorphism.rightUnitor i).toGeometricIso.alpha.symm =
          (Functor.leftUnitor (GeometricMorphism.id J).L).symm := by rfl
      dsimp only [σ]
      rw [ringedToposIsoSymm_toGeometricIso, hα]
      dsimp only [i, f, g, ringedToposMorphismOfRingMap, RingedToposMorphism.id]
      with_reducible_and_instances exact
      (CotangentLocal.ringMapSquareUnit (GeometricMorphism.id J) a).1)
    (by
      have hα : (RingedToposMorphism.leftUnitor i).toGeometricIso.alpha.symm =
          (Functor.rightUnitor (GeometricMorphism.id J).L).symm := by rfl
      dsimp only [τ]
      rw [ringedToposIsoSymm_toGeometricIso, hα]
      dsimp only [i, f, g, ringedToposMorphismOfRingMap, RingedToposMorphism.id]
      with_reducible_and_instances exact
      (CotangentLocal.ringMapSquareUnit (GeometricMorphism.id J) a).2)
  obtain ⟨ht, hs⟩ := coneSpecialization_pullbackUnit i τ σ
    (by dsimp only [τ]; rw [ringedToposIsoSymm_alpha]; rfl)
    (by dsimp only [σ]; rw [ringedToposIsoSymm_alpha]; rfl)
  let L := cotangentCochainComplexOfSheafMap α
  let F := (modulePullback B C i).mapHomologicalComplex (ComplexShape.up ℤ)
  let r := Functor.mapHomologicalComplexCompIso
    ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i g)).symm (ComplexShape.up ℤ)
  let t := Functor.mapHomologicalComplexCompIso
    ((modulePullbackTwoIso τ).trans (modulePullbackCompIso f i)).symm (ComplexShape.up ℤ)
  have hr : G.inv.app (F.obj L) = r.inv.app L := by
    apply HomologicalComplex.Hom.ext; funext n
    exact (hs (L.X n)).symm
  have he : t.inv.app L = F.map (E.inv.app L) := by
    apply HomologicalComplex.Hom.ext; funext n
    exact ht (L.X n)
  have hn := G.inv.naturality (ringedCotangentCompositionChainMap α β)
  dsimp only [Functor.id_map] at hn
  dsimp only [x, y]
  rw [Functor.map_comp, ← he, ← Category.assoc, hn, Category.assoc, h, hr, ← Category.assoc,
    ← Category.assoc, Iso.inv_hom_id_app]
  with_reducible_and_instances exact congrArg (fun z => z ≫ ringedCotangentCompositionChainMap (𝟙 B) β) (Category.id_comp _)

end HodgeAtoms.Stack
