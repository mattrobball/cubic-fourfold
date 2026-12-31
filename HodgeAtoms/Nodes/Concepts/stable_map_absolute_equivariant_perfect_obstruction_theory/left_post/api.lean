module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_identity
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
set_option backward.isDefEq.respectTransparency false
open PresheafCotangent PresheafPolynomial
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
open AlgebraicTopology
/-- Changing the base over the identity is induced by the corresponding simplicial map. -/
@[blueprint "HodgeAtoms.Stack.towerIdentityChange_realization"]
theorem towerIdentityChange_realization {P A' : Sheaf K CommRingCat.{w}}
    (r : P ⟶ R) (s : A' ⟶ R) (k : P ⟶ A') (h : k ≫ s = r) :
    let e := RingedToposMorphism.id R
    let d := (RingedToposMorphism.inverseImageIdentityComparison K).hom.app P ≫ k
    ∀ hd : (ringedInverseImage e.geometric).map r ≫ e.structureMap = d ≫ s,
    let hI := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R) e
    letI := hI.choose
    letI := hI.choose_spec
    cotangentIdentityChange r s k h =
      (totalPullbackIdentityComparison.{w} R).inv.app _ ≫ ringedToposCotangentMap r s e d hd := by
  intro e d hd hI
  rfl

/-- The base change isomorphism acts by the identity-site change of base. -/
@[blueprint "HodgeAtoms.Stack.towerBaseChangeIso_hom"]
theorem towerBaseChangeIso_hom {P A' : Sheaf K CommRingCat.{w}}
    (r : P ⟶ R) (s : A' ⟶ R) (k : P ≅ A') (h : k.hom ≫ s = r) :
    (cotangentTowerBaseChangeIso r s k h).hom = cotangentIdentityChange r s k.hom h := by
  rfl

variable
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Simplicial postcomposition passes through cotangent transfer and derived realization. -/
@[blueprint "HodgeAtoms.Stack.towerTransfer_postcompose"]
theorem towerTransfer_postcompose (t : A ⟶ B) (g : RingedToposMorphism B R)
    {P A' : Sheaf K CommRingCat.{w}} (r : P ⟶ R) (s : A' ⟶ R)
    (a : (ringedInverseImage g.geometric).obj A ⟶ P)
    (c : (ringedInverseImage g.geometric).obj A ⟶ A')
    (ha : (ringedInverseImage g.geometric).map t ≫ g.structureMap = a ≫ r)
    (hc : (ringedInverseImage g.geometric).map t ≫ g.structureMap = c ≫ s)
    (j : cotangentSimplicialModuleOfSheafMap r ⟶ cotangentSimplicialModuleOfSheafMap s)
    (hj : (ringedToposCotangentSimplicialMap_exists t s g c hc).choose =
      (ringedToposCotangentSimplicialMap_exists t r g a ha).choose ≫
        Functor.whiskerRight j (moduleDirectImage g)) :
    ringedToposCotangentMap t r g a ha ≫
      DerivedCategory.Q.map ((ComplexShape.embeddingDownNat.extendFunctor (SheafOfModules.{w} (ringCatSheaf R))).map
        ((alternatingFaceMapComplex (SheafOfModules.{w} (ringCatSheaf R))).map j)) = ringedToposCotangentMap t s g c hc := by
  let adj := (modulePullbackDirectImageAdjunction B R g).whiskerRight SimplexCategoryᵒᵖ
  let u := (ringedToposCotangentSimplicialMap_exists t r g a ha).choose
  rw [ringedToposCotangentMap_eq_transferMap, ringedToposCotangentMap_eq_transferMap]
  unfold cotangentTransferComplexMap
  dsimp only
  rw [hj]
  erw [adj.homEquiv_naturality_right_symm u j]
  simp only [Functor.map_comp, Category.assoc]
  all_goals rfl

end HodgeAtoms.Stack
