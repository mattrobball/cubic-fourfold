module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections

@[expose] public noncomputable section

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

/-- The simplicial sheaf of modules `Ω_{P_•/g⁻¹A} ⊗ R` of the tower resolution of
`g⁻¹A → g⁻¹B → R`. -/
def towerFirstSimplicial (t : A ⟶ B)
    (g : RingedToposMorphism (J := J) (K := K) B R) :
    SimplicialObject (SheafOfModules.{w} (ringCatSheaf R)) :=
  let a := (ringedInverseImage g.geometric).map t
  let F := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
  (towerStages a.hom g.structureMap.hom ⋙ towerLeftAug a.hom g.structureMap.hom ⋙
    PresheafCotangent.augmentedDifferentials (a.hom ≫ g.structureMap.hom)) ⋙ F

/-- Maps from the simplicial cotangent module of `t` to the direct image of the first
tower term. -/
abbrev CotangentTowerPullbackMap (t : A ⟶ B)
    (g : RingedToposMorphism (J := J) (K := K) B R) :=
  cotangentSimplicialModuleOfSheafMap t ⟶ towerFirstSimplicial t g ⋙ moduleDirectImage g

/-- `κ` is the map from the simplicial cotangent module of `t : A ⟶ B` to the direct image of
the first tower term that sends the differential of a polynomial section to the differential
of its image, through a simplicial comparison `ℓ` of the standard resolution of `g⁻¹B` over
`g⁻¹A` with the first resolved algebras, under `g⁻¹A` and over `g⁻¹B`. -/
@[blueprint "cotangent_tower_pullback_comparison", no_expose]
def IsCotangentTowerPullbackComparison (t : A ⟶ B) (g : RingedToposMorphism B R)
    (κ : CotangentTowerPullbackMap t g) : Prop :=
  let a := (ringedInverseImage g.geometric).map t
  let b := g.structureMap
  let Y := towerStages a.hom b.hom
  let S := presheafCotangentAugmentedStages a.hom
  ∃ ℓ : ∀ n, (S.obj n).left.right ⟶ (Y.obj n).left.left.right,
    (∀ {n m} (θ : n ⟶ m), (S.map θ).left.right ≫ ℓ m = ℓ n ≫ (Y.map θ).left.left.right) ∧
    (∀ n, (S.obj n).left.hom ≫ ℓ n = (Y.obj n).left.left.hom) ∧
    (∀ n, ℓ n ≫ (Y.obj n).hom.left.right = (S.obj n).hom.right) ∧
    ∀ (n : ℕ) (V : C) (U : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : ((presheafCotangentAugmentedStages (Sheaf.homEquiv t)).obj
        (op (SimplexCategory.mk n))).left.right.obj (op V)),
      let G := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})
      let α := cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj A)) p
      let β := cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj B)) p
      let y := (PresheafPolynomial.stageEquiv a.hom (op U) (n + 1)).symm
        (TauCeti.PolynomialResolution.map α β (n + 1)
          (PresheafPolynomial.stageEquiv t.hom (op V) (n + 1) x))
      let Q := (towerLeftAug a.hom b.hom).obj (Y.obj (op (SimplexCategory.mk n)))
      evaluateDirectImageSection
          (F := G.obj ((towerFirstSimplicial t g).obj (op (SimplexCategory.mk n)))) g.geometric p
          ((κ.app (op (SimplexCategory.mk n))).val.app (op V) (cotangentSheafGenerator t n V x)) =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          (PresheafCotangent.augmentedModule Q)).app (op U)
          (PresheafCotangent.generator Q (op U)
            ((ℓ (op (SimplexCategory.mk n))).app (op U) y))

end HodgeAtoms.Stack
