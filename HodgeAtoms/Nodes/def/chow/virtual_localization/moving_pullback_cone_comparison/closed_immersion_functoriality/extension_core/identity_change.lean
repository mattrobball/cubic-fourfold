module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_square
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_identity
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_post.api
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
/-- The right side of the identity square realizes the derived change of base
from the first ring of the tower to the middle ring. -/
theorem coneSpecialization_identityChange :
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
    DerivedCategory.Q.map y =
      cotangentIdentityChange (α ≫ β) (𝟙 B ≫ β) α (by rw [Category.id_comp]) := by
  intro g u a hb G y
  have h := (towerIdentityChange_realization (α ≫ β) (𝟙 B ≫ β) α
    (by rw [Category.id_comp]) hb).trans
      (towerIdentityTransfer (α ≫ β) (𝟙 B ≫ β) a hb)
  refine Eq.trans ?_ h.symm
  apply congrArg DerivedCategory.Q.map
  dsimp only [y]
  have hc := towerIdentityCochain (α ≫ β) (𝟙 B ≫ β) a hb
  rw [hc]
  exact Iso.inv_hom_id_app_assoc G _ _

end HodgeAtoms.Stack
