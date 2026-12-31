module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_square
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_acyclic
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_negative
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_generators
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_variables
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
/-- For a locally surjective second ring map, every projection realizing
the normalized identity square is epic on degree minus one homology. -/
theorem coneSpecialization_identityEpi (hs : Sheaf.IsLocallySurjective β) :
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
    ∀ (p : Q.obj (mappingCone d) ⟶ Q.obj (cotangentCochainComplexOfSheafMap (𝟙 B ≫ β))),
      p ≫ Q.map (mappingCone.inr v) =
        Q.map (mappingCone.map d v (F.map x) y (coneSpecialization_identitySquare α β)) →
      Epi ((homologyFunctor _ (-1)).map p) := by
  intro f g i u a ha hb
  let := (modulePullback_preserves_kflat_and_quasi_iso B B f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso C C g).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
  intro E G x y d v F p hp
  exact coneSpecialization_coneEpiOfNegative d v (F.map x) y (coneSpecialization_identitySquare α β)
    (coneSpecialization_identityAcyclic β) p hp
    (coneSpecialization_coneGenerators α β hs x y (coneSpecialization_identitySquare α β)
      (coneSpecialization_identityVariables α ha))

end HodgeAtoms.Stack
