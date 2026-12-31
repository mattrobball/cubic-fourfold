module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_epi
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_change_comp
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_projection
public section
open CochainComplex DerivedCategory
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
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
set_option backward.isDefEq.respectTransparency false in
/-- The composition cone projects onto the relative cotangent complex in degree minus one. The comparison is normalized by the identity tower and respects an arbitrary isomorphic change of the base ring. -/
theorem coneSpecialization_ringedProjection (hs : Sheaf.IsLocallySurjective β) :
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
    let d := ringedCotangentCompositionChainMap α β
    let v := ringedCotangentCompositionChainMap (𝟙 B) β
    let F := (modulePullback B C i).mapHomologicalComplex (ComplexShape.up ℤ)
    let r := cotangentTowerBaseChangeIso (𝟙 B ≫ β) β (Iso.refl B) rfl
    ∃ p : Q.obj (mappingCone d) ⟶ Q.obj (cotangentCochainComplexOfSheafMap β),
      (p ≫ r.inv) ≫ Q.map (mappingCone.inr v) =
        Q.map (mappingCone.map d v (F.map x) y (coneSpecialization_identitySquare α β)) ∧
      Epi ((homologyFunctor _ (-1)).map p) ∧
      ∀ {A' : Sheaf J CommRingCat.{w}} (s : A' ⟶ C) (k : A ≅ A') (z : A' ⟶ B)
        (ha : k.hom ≫ s = α ≫ β) (hz : z ≫ β = s), k.hom ≫ z = α →
        Q.map (mappingCone.inr d) ≫ p =
          (cotangentTowerBaseChangeIso (α ≫ β) s k ha).hom ≫ cotangentIdentityChange s β z hz := by
  intro f g i u a ha hb
  let := (modulePullback_preserves_kflat_and_quasi_iso B B f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso C C g).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
  intro E G x y d v F r
  obtain ⟨p,hp,hr,_⟩ := coneSpecialization_coneProjection d v (F.map x) y
    (coneSpecialization_identitySquare α β) (coneSpecialization_identityAcyclic β)
  refine ⟨p ≫ r.hom, ?_, ?_, ?_⟩
  · rw [Category.assoc p, Iso.hom_inv_id, Category.comp_id]
    exact hp
  · have := coneSpecialization_identityEpi α β hs p hp
    rw [Functor.map_comp]
    infer_instance
  · intro A' s k z h hz hk
    rw [← Category.assoc, hr]
    exact (coneSpecialization_identityChange_comp α β s k z h hz hk).symm
end HodgeAtoms.Stack
