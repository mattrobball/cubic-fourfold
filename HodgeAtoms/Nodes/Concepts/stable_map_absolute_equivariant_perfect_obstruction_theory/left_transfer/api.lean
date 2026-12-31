module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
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
open AlgebraicTopology
/-- If the two simplicial transfers factor through a common source, equality after
derived realization on that source implies equality after derived pullback. -/
@[blueprint "HodgeAtoms.Stack.towerTransfer_after"]
theorem towerTransfer_after (t : A ⟶ B) (g : RingedToposMorphism B R)
    {A' : Sheaf K CommRingCat.{w}} (s : A' ⟶ R)
    (k : (ringedInverseImage g.geometric).obj A ⟶ A')
    (h : (ringedInverseImage g.geometric).map t ≫ g.structureMap = k ≫ s)
    (κ : CotangentTowerPullbackMap t g)
    {W : SimplicialObject (SheafOfModules.{w} (ringCatSheaf R))}
    (u : cotangentSimplicialModuleOfSheafMap t ⟶ W ⋙ moduleDirectImage g)
    (i : W ⟶ towerFirstSimplicial t g) (j : W ⟶ cotangentSimplicialModuleOfSheafMap s)
    (hi : κ = u ≫ Functor.whiskerRight i (moduleDirectImage g))
    (hj : (ringedToposCotangentSimplicialMap_exists t s g k h).choose =
      u ≫ Functor.whiskerRight j (moduleDirectImage g)) :
    let L := alternatingFaceMapComplex (SheafOfModules.{w} (ringCatSheaf R)) ⋙
      ComplexShape.embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q
    ∀ m : L.obj (towerFirstSimplicial t g) ⟶ L.obj (cotangentSimplicialModuleOfSheafMap s),
      L.map i ≫ m = L.map j →
      cotangentTowerPullbackDerivedMap t g κ ≫ m = ringedToposCotangentMap t s g k h := by
  intro L m hm
  let F := modulePullback B R g
  let adj := (modulePullbackDirectImageAdjunction B R g).whiskerRight SimplexCategoryᵒᵖ
  letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B R g).choose
  let S := cotangentSimplicialModuleOfSheafMap t
  let v : S ⋙ F ⟶ W := (adj.homEquiv S W).symm u
  let E := alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let X := (alternatingFaceMapComplex _).obj S
  let N := ComplexShape.embeddingDownNat.extendFunctor (SheafOfModules.{w} (ringCatSheaf R))
  let r := (HomologicalComplex.mapExtendCanonicalIso F X ComplexShape.embeddingDownNat).hom ≫
    N.map (E.app S).hom
  let φ := (ringedToposPullbackCochainComparison B R g).app
    (cotangentCochainComplexOfSheafMap.{w} t) ≫ DerivedCategory.Q.map r ≫ L.map v
  have eq₁ : cotangentTowerPullbackDerivedMap t g κ = φ ≫ L.map i := by
    rw [hi]
    unfold cotangentTowerPullbackDerivedMap
    dsimp only
    erw [adj.homEquiv_naturality_right_symm u i]
    dsimp only [φ, L, r, v, Functor.comp_map]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  have eq₂ : ringedToposCotangentMap t s g k h = φ ≫ L.map j := by
    rw [ringedToposCotangentMap_eq_transferMap]
    unfold cotangentTransferComplexMap
    dsimp only
    rw [hj]
    erw [adj.homEquiv_naturality_right_symm u j]
    dsimp only [φ, L, r, v, Functor.comp_map]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  rw [eq₁, Category.assoc, hm, eq₂]

/-- A derived tower comparison has a simplicial witness with the prescribed generator action. -/
@[blueprint "HodgeAtoms.Stack.IsCotangentTowerPullbackDerivedMap_iff"]
theorem IsCotangentTowerPullbackDerivedMap_iff (t : A ⟶ B) (g : RingedToposMorphism B R)
    (ζ : (ringedToposTotalLeftPullback B R g).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)) ⟶
      DerivedCategory.Q.obj
        (cotangentTowerRow ((ringedInverseImage g.geometric).map t) g.structureMap).X₁) :
    IsCotangentTowerPullbackDerivedMap t g ζ ↔
  ∃ κ : CotangentTowerPullbackMap t g,
    IsCotangentTowerPullbackComparison t g κ ∧ ζ = cotangentTowerPullbackDerivedMap t g κ := Iff.rfl
end HodgeAtoms.Stack
