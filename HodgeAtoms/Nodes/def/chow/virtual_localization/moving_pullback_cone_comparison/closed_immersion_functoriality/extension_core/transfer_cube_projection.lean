module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_cube
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_acyclic
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CotangentLocal
open CochainComplex DerivedCategory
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
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The cone projection to the relative cotangent complex commutes with transfer
of towers, for any projections characterized by the identity squares. -/
theorem coneSpecialization_transferCubeProjection
    {D' : Type w} [SmallCategory D'] {J' : GrothendieckTopology D'}
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A' B' C' : Sheaf J' CommRingCat.{w}} (α' : A' ⟶ B') (β' : B' ⟶ C')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C'))]
    (g : RingedToposMorphism C C')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (b : (ringedInverseImage g.geometric).obj B ⟶ B')
    (ha : (ringedInverseImage g.geometric).map α ≫ b = a ≫ α')
    (hb : (ringedInverseImage g.geometric).map β ≫ g.structureMap = b ≫ β') :
    let f : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B C' := ⟨g.geometric, b ≫ β'⟩
    let i := ringedToposMorphismOfRingMap β
    let j := ringedToposMorphismOfRingMap β'
    let hc : (ringedInverseImage g.geometric).map (α ≫ β) ≫ g.structureMap = a ≫ (α' ≫ β') := by
      rw [Functor.map_comp, Category.assoc, hb, ← Category.assoc, ha, Category.assoc]
    let hd : (ringedInverseImage g.geometric).map (𝟙 B ≫ β) ≫ g.structureMap =
        b ≫ (𝟙 B' ≫ β') := by simpa only [Category.id_comp] using hb
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B' C' j).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' p).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (i.comp g)).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (f.comp j)).choose
    let L := cotangentCochainComplexOfSheafMap α
    let f₁ := RingedToposMorphism.id B
    let g₁ := RingedToposMorphism.id C
    let u := RingedToposMorphism.inverseImageIdentityComparison J
    let a₁ := u.hom.app A ≫ α
    let ha₁ : (ringedInverseImage f₁.geometric).map α ≫ f₁.structureMap = a₁ ≫ 𝟙 B := by
      rw [Category.comp_id]; exact u.hom.naturality α
    let hb₁ : (ringedInverseImage g₁.geometric).map (α ≫ β) ≫ g₁.structureMap = a₁ ≫ (𝟙 B ≫ β) := by
      rw [Category.id_comp, show a₁ = u.hom.app A ≫ α from rfl, Category.assoc]; exact u.hom.naturality (α ≫ β)
    letI := (modulePullback_preserves_kflat_and_quasi_iso B B f₁).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C C g₁).choose
    let E := (NatIso.mapHomologicalComplex (modulePullbackIdIso B) (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let G := (NatIso.mapHomologicalComplex (modulePullbackIdIso C) (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let x := E.inv.app (cotangentCochainComplexOfSheafMap α) ≫
      cotangentTransferComplexMap α (𝟙 B) f₁ a₁ ha₁
    let y := G.inv.app (cotangentCochainComplexOfSheafMap (α ≫ β)) ≫
      cotangentTransferComplexMap (α ≫ β) (𝟙 B ≫ β) g₁ a₁ hb₁
    let f₁' := RingedToposMorphism.id B'
    let g₁' := RingedToposMorphism.id C'
    let u' := RingedToposMorphism.inverseImageIdentityComparison J'
    let a₁' := u'.hom.app A' ≫ α'
    let ha₁' : (ringedInverseImage f₁'.geometric).map α' ≫ f₁'.structureMap = a₁' ≫ 𝟙 B' := by
      rw [Category.comp_id]; exact u'.hom.naturality α'
    let hb₁' : (ringedInverseImage g₁'.geometric).map (α' ≫ β') ≫ g₁'.structureMap = a₁' ≫ (𝟙 B' ≫ β') := by
      rw [Category.id_comp, show a₁' = u'.hom.app A' ≫ α' from rfl, Category.assoc]; exact u'.hom.naturality (α' ≫ β')
    letI := (modulePullback_preserves_kflat_and_quasi_iso B' B' f₁').choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C' C' g₁').choose
    let E' := (NatIso.mapHomologicalComplex (modulePullbackIdIso B') (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let G' := (NatIso.mapHomologicalComplex (modulePullbackIdIso C') (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let x' := E'.inv.app (cotangentCochainComplexOfSheafMap α') ≫
      cotangentTransferComplexMap α' (𝟙 B') f₁' a₁' ha₁'
    let y' := G'.inv.app (cotangentCochainComplexOfSheafMap (α' ≫ β')) ≫
      cotangentTransferComplexMap (α' ≫ β') (𝟙 B' ≫ β') g₁' a₁' hb₁'
    let R := (modulePullback C C' g).mapHomologicalComplex (ComplexShape.up ℤ)
    let U := (modulePullback B C i).mapHomologicalComplex (ComplexShape.up ℤ)
    let V := (modulePullback B' C' j).mapHomologicalComplex (ComplexShape.up ℤ)
    let d := ringedCotangentCompositionChainMap α β
    let v := ringedCotangentCompositionChainMap (𝟙 B) β
    let d' := ringedCotangentCompositionChainMap α' β'
    let v' := ringedCotangentCompositionChainMap (𝟙 B') β'
    let z := cotangentTransferComplexMap (α ≫ β) (α' ≫ β') g a hc
    let w := cotangentTransferComplexMap (𝟙 B ≫ β) (𝟙 B' ≫ β') g b hd
    let Z := cotangentCochainComplexOfSheafMap (𝟙 B ≫ β)
    let Z' := cotangentCochainComplexOfSheafMap (𝟙 B' ≫ β')
    ∀ (T : DerivedCategory (SheafOfModules.{w} (ringCatSheaf C)) ⥤
        DerivedCategory (SheafOfModules.{w} (ringCatSheaf C')))
      (η : Q ⋙ T ≅ R ⋙ Q)
      (π : Q.obj (mappingCone d) ⟶ Q.obj Z)
      (π' : Q.obj (mappingCone d') ⟶ Q.obj Z'),
      π ≫ Q.map (mappingCone.inr v) =
        Q.map (mappingCone.map d v (U.map x) y (coneSpecialization_identitySquare α β)) →
      π' ≫ Q.map (mappingCone.inr v') =
        Q.map (mappingCone.map d' v' (V.map x') y' (coneSpecialization_identitySquare α' β')) →
    ∃ (σ : RingedToposMorphism.Iso p (i.comp g)) (τ : RingedToposMorphism.Iso p (f.comp j)),
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm ∧
    τ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm ∧
    let r := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i g)).symm (ComplexShape.up ℤ)
    let t := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso τ).trans (modulePullbackCompIso f j)).symm (ComplexShape.up ℤ)
    let l := r.hom.app L ≫ t.inv.app L ≫ V.map (cotangentTransferComplexMap α α' f a ha)
    ∃ top : R.map d ≫ z = l ≫ d',
      T.map π ≫ (η.app Z).hom ≫ Q.map w =
        (η.app (mappingCone d)).hom ≫
          Q.map (mappingCone.mapHomologicalComplexIso d (modulePullback C C' g)).hom ≫
          Q.map (mappingCone.map (R.map d) d' l z top) ≫ π' := by
  refine fun T η π π' hπ hπ' => ?_
  let := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
  obtain ⟨σ, τ, hσ, hτ, top, bot, sq, sq', hx, hy⟩ :=
    coneSpecialization_transferCube α β α' β' g a b ha hb
  exact ⟨σ, τ, hσ, hτ, top,
    coneSpecialization_transferProjection (modulePullback C C' g) T η _ _ _ _ sq π hπ
      _ _ _ _ sq' (coneSpecialization_identityAcyclic β') π' hπ' _ _ _ _ top bot hx.symm hy.symm⟩

end HodgeAtoms.Stack
