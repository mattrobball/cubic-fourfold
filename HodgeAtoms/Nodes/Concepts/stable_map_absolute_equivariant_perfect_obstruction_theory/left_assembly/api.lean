module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
public import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroGenerators
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_lifts
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_transfer.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_prism
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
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


/-- Realization in the derived category after any functor to sheaves of modules
identifies simplicially homotopic maps. -/
@[blueprint "HodgeAtoms.Stack.towerCochainMap_homotopy"]
theorem towerCochainMap_homotopy {V : Type (w+1)} [Category.{w} V]
    (F : V ⥤ PresheafOfModulesOfCommRing.{w} R.obj)
    {X Y : SimplicialObject V} (f g : X ⟶ Y)
    (hp : Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g) :
    let L := towerCochainFunctor R ⋙ DerivedCategory.Q
    L.map (Functor.whiskerRight f F) = L.map (Functor.whiskerRight g F) := by
  intro L
  induction hp with
  | rel f g hfg =>
    obtain ⟨H⟩ := hfg
    exact DerivedCategory.Q_map_eq_of_homotopy (SheafOfModules.{w} (ringCatSheaf R))
      (((H.whiskerRight F).whiskerRight (PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj))).toChainHomotopy.extend ComplexShape.embeddingDownNat)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- Realizing the composite with the first tower arrow gives the same map as
realizing any lift of the augmentation into the ordinary composite resolution. -/
@[blueprint "HodgeAtoms.Stack.towerFirstComposite_map"]
theorem towerFirstComposite_map {A P : Sheaf K CommRingCat.{w}} (a : A ⟶ P) (b : P ⟶ R)
    (c : towerStages a.hom b.hom ⋙ towerRightAug a.hom b.hom ⟶
      presheafCotangentAugmentedStages (a.hom ≫ b.hom)) :
    let S := presheafCotangentAugmentedStages a.hom ⋙
      Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
    let D₀ := augmentedDifferentials (a.hom ≫ b.hom)
    let N := (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj D₀ ⋙ towerCochainFunctor R ⋙ DerivedCategory.Q
    ∀ (i : S ⟶ towerStages a.hom b.hom ⋙ towerLeftAug a.hom b.hom)
      (j : S ⟶ presheafCotangentAugmentedStages (a.hom ≫ b.hom)),
      N.map i ≫ DerivedCategory.Q.map (cotangentTowerRow.{w} a b).f ≫
        DerivedCategory.Q.map (towerMiddleCochainMap.{w} a b c) = N.map j := by
  intro S D₀ N i j
  let l := Functor.whiskerLeft (towerStages a.hom b.hom) (towerAugMap a.hom b.hom)
  have he : N.map (i ≫ l ≫ c) = N.map j :=
    towerCochainMap_homotopy (R := R) D₀ (i ≫ l ≫ c) j
      (presheafCotangentAugmentedStages_homotopy a.hom b.hom (i ≫ l ≫ c) j)
  rw [N.map_comp, N.map_comp] at he
  exact he

/-- The first tower arrow followed by the comparison to the composite realizes the ordinary transfer before changing the base by an isomorphism. -/
@[blueprint "HodgeAtoms.Stack.towerMiddleCompositeTransfer"]
theorem towerMiddleCompositeTransfer (t₀ : A ⟶ B) (g : RingedToposMorphism B R) :
    let a := (ringedInverseImage g.geometric).map t₀
    let b := g.structureMap
    ∀ (c : towerStages a.hom b.hom ⋙ towerRightAug a.hom b.hom ⟶
      presheafCotangentAugmentedStages (a.hom ≫ b.hom))
      (ζ : (ringedToposTotalLeftPullback B R g).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{w} t₀)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{w} a b).X₁),
      IsCotangentTowerPullbackDerivedMap.{w} t₀ g ζ →
      ζ ≫ DerivedCategory.Q.map (cotangentTowerRow.{w} a b).f ≫
          DerivedCategory.Q.map (towerMiddleCochainMap.{w} a b c) =
        ringedToposCotangentMap t₀ (a ≫ b) g (𝟙 _) (Category.id_comp _).symm := by
  intro a b c ζ hζ
  obtain ⟨κ, hκ, rfl⟩ := (IsCotangentTowerPullbackDerivedMap_iff t₀ g ζ).mp hζ
  let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
  let D₀ := augmentedDifferentials (a.hom ≫ b.hom)
  obtain ⟨v, i, j, hi, hj⟩ := towerLeftTransferLifts.{w} t₀ g κ hκ
  let S := presheafCotangentAugmentedStages a.hom ⋙
    Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
  exact towerTransfer_after.{w} (W := (S ⋙ D₀) ⋙ Sh) t₀ g (a ≫ b) (𝟙 _) (Category.id_comp _).symm κ v
    (Functor.whiskerRight (Functor.whiskerRight i D₀) Sh)
    (Functor.whiskerRight (Functor.whiskerRight j D₀) Sh) hi hj
    (DerivedCategory.Q.map (cotangentTowerRow.{w} a b).f ≫
      DerivedCategory.Q.map (towerMiddleCochainMap.{w} a b c))
    (towerFirstComposite_map a b c i j)

end HodgeAtoms.Stack
