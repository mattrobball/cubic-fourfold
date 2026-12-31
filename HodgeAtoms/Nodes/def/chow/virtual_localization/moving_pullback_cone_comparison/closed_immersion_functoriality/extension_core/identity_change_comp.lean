module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_change
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_post.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post.api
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
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]

attribute [local irreducible] ringedInverseImage
attribute [local implicit_reducible] ringedToposMorphismOfRingMap RingedToposMorphism.id
set_option backward.isDefEq.respectTransparency false in
/-- A change of presentation of the composite followed by the middle-ring
projection agrees with the normalized cochain projection and the identity
change of presentation of the second ring map. -/
theorem coneSpecialization_identityChange_comp {A' : Sheaf J CommRingCat.{w}}
    (s : A' ⟶ C) (k : A ≅ A') (z : A' ⟶ B)
    (ha : k.hom ≫ s = α ≫ β) (hz : z ≫ β = s) (hk : k.hom ≫ z = α) :
    let g := RingedToposMorphism.id C
    let u := RingedToposMorphism.inverseImageIdentityComparison J
    let a := u.hom.app A ≫ α
    let hb : (ringedInverseImage g.geometric).map (α ≫ β) ≫ g.structureMap = a ≫ (𝟙 B ≫ β) := by
      rw [Category.id_comp, show a = u.hom.app A ≫ α from rfl, Category.assoc]; exact u.hom.naturality (α ≫ β)
    letI := (modulePullback_preserves_kflat_and_quasi_iso C C g).choose
    let G := (NatIso.mapHomologicalComplex (modulePullbackIdIso C) (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let y := G.inv.app (cotangentCochainComplexOfSheafMap (α ≫ β)) ≫
      cotangentTransferComplexMap (α ≫ β) (𝟙 B ≫ β) g a hb
    (cotangentTowerBaseChangeIso (α ≫ β) s k ha).hom ≫ cotangentIdentityChange s β z hz =
      DerivedCategory.Q.map y ≫
        (cotangentTowerBaseChangeIso (𝟙 B ≫ β) β (Iso.refl B) rfl).hom := by
  intro g u a hb G y
  have eq : DerivedCategory.Q.map y =
      cotangentIdentityChange (α ≫ β) (𝟙 B ≫ β) α (by rw [Category.id_comp]) :=
    coneSpecialization_identityChange α β
  rw [eq, towerBaseChangeIso_hom, towerBaseChangeIso_hom]
  exact (cotangentIdentityChange_comp _ _ _ _ _ α ha hz rfl hk).trans
    (cotangentIdentityChange_comp (α ≫ β) (𝟙 B ≫ β) β α (𝟙 B) α (by rw [Category.id_comp]) rfl rfl (Category.comp_id α)).symm

end HodgeAtoms.Stack
