module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_comparison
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

/-- A simplicial pullback comparison is characterized by an augmented lift
and the induced formula on evaluated polynomial generators. -/
@[blueprint "HodgeAtoms.Stack.IsCotangentTowerPullbackComparison_iff"]
theorem IsCotangentTowerPullbackComparison_iff (t : A ⟶ B) (g : RingedToposMorphism B R)
    (κ : CotangentTowerPullbackMap t g) :
    IsCotangentTowerPullbackComparison t g κ ↔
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
            ((ℓ (op (SimplexCategory.mk n))).app (op U) y)) := Iff.rfl

end HodgeAtoms.Stack
