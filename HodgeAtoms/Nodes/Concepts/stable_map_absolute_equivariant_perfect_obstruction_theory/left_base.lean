module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_post.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post
public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
set_option backward.isDefEq.respectTransparency false
open PresheafCotangent PresheafPolynomial
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]

/-- Changing the base by an isomorphism after a cotangent transfer agrees with using the composite base map. -/
@[blueprint "HodgeAtoms.Stack.towerCotangentMap_baseIso"]
theorem towerCotangentMap_baseIso (t : A ⟶ B) (g : RingedToposMorphism B R)
    {A' : Sheaf K CommRingCat.{w}} (s : A' ⟶ R)
    (k : (ringedInverseImage g.geometric).obj A ≅ A')
    (h : k.hom ≫ s = (ringedInverseImage g.geometric).map t ≫ g.structureMap) :
    let a := (ringedInverseImage g.geometric).map t
    let b := g.structureMap
    ringedToposCotangentMap t (a ≫ b) g (𝟙 _) (Category.id_comp _).symm ≫
        (cotangentTowerBaseChangeIso (a ≫ b) s k h).hom =
      ringedToposCotangentMap t s g k.hom h.symm := by
  intro a b
  rw [towerBaseChangeIso_hom]
  exact ringedToposCotangentMap_postcomp t (a ≫ b) s g (𝟙 _) k.hom k.hom
    (Category.id_comp _).symm h h.symm (Category.id_comp _)
end HodgeAtoms.Stack
