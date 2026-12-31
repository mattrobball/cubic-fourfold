module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.first.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coeff.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.factor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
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

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The ordinary resolution of the inverse image maps to the first tower
term by the first projection comparison, after changing augmentation. -/
theorem towerFirstSimplicialMap (t : A ⟶ B) (g : RingedToposMorphism B R) :
    let a := (ringedInverseImage g.geometric).map t
    let b := g.structureMap
    let Y := towerStages a.hom b.hom
    let S := presheafCotangentAugmentedStages a.hom
    let L := SheafOfModules.restrictScalars.{w}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map b)
    ∃ (ℓ : ∀ n, (S.obj n).left.right ⟶ (Y.obj n).left.left.right)
      (e : cotangentSimplicialModuleOfSheafMap a ⟶ towerFirstSimplicial t g ⋙ L),
      (∀ {n m} (θ : n ⟶ m), (S.map θ).left.right ≫ ℓ m = ℓ n ≫ (Y.map θ).left.left.right) ∧
      (∀ n, (S.obj n).left.hom ≫ ℓ n = (Y.obj n).left.left.hom) ∧
      (∀ n, ℓ n ≫ (Y.obj n).hom.left.right = (S.obj n).hom.right) ∧
      ∀ (n : ℕ) (U : D) (y : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op U)),
        let Q := (towerLeftAug a.hom b.hom).obj (Y.obj (op (SimplexCategory.mk n)))
        (e.app (op (SimplexCategory.mk n))).val.app (op U) (cotangentSheafGenerator a n U y) =
          ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (augmentedModule Q)).app (op U)
            (generator Q (op U) ((ℓ (op (SimplexCategory.mk n))).app (op U) y)) := by
  intro a b Y S L
  let Z := Y ⋙ towerLeftAug a.hom b.hom
  obtain ⟨r, hr⟩ := towerLeftComparison a.hom b.hom
  let ℓ : ∀ n, (S.obj n).left.right ⟶ (Y.obj n).left.left.right := fun n => (r.app n).right
  have hn {n m} (θ : n ⟶ m) :
      (S.map θ).left.right ≫ ℓ m = ℓ n ≫ (Y.map θ).left.left.right :=
    congrArg (fun k : (S.obj n).left ⟶ (Y.obj m).left.left => k.right) (r.naturality θ)
  have hc (n) : (S.obj n).left.hom ≫ ℓ n = (Y.obj n).left.left.hom := Under.w (r.app n)
  have he (n) : ℓ n ≫ (Y.obj n).hom.left.right = (S.obj n).hom.right := by
    have h : (S.obj n).hom = r.app n ≫ (Y.obj n).hom.left := eq_of_heq (hr n)
    exact congrArg (fun k : (S.obj n).left ⟶ Under.mk a.hom => k.right) h.symm
  have hZ (n) : ℓ n ≫ (Z.obj n).hom.right = (S.obj n).hom.right ≫ b.hom := by
    change ℓ n ≫ (Y.obj n).hom.left.right ≫ b.hom = _
    rw [← Category.assoc, he]
  obtain ⟨f, hf⟩ := augmentedDifferentials_changeAugmentation a.hom b.hom S Z ℓ hn hZ hc
  obtain ⟨e, h⟩ := sheafifyRestrictScalarsMap
    ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map b)
    (S ⋙ augmentedDifferentials a.hom) (Z ⋙ augmentedDifferentials (a.hom ≫ b.hom)) f
  refine ⟨ℓ, e, hn, hc, he, ?_⟩
  intro n U y Q
  rw [cotangentSheafGenerator_eq]
  let i := op (SimplexCategory.mk n)
  refine (h i (op U) (generator (S.obj i) (op U) y)).trans ?_
  exact congrArg (fun z : (augmentedModule Q).obj (op U) =>
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
      (augmentedModule Q)).app (op U) z) (hf i (op U) y)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Evaluation of the direct image of a module morphism commutes with its action on sections. -/
theorem moduleDirectImage_evaluate_map (g : RingedToposMorphism B R)
    {M N : SheafOfModules.{w} (ringCatSheaf R)} (e : M ⟶ N)
    {V : C} {U : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (s : ((moduleDirectImage g).obj M).val.obj (op V)) :
    let F := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    evaluateDirectImageSection (F := F.obj N) g.geometric p
      ((((moduleDirectImage g).map e).val.app (op V)).hom s) =
      (e.val.app (op U)) (evaluateDirectImageSection (F := F.obj M) g.geometric p s) := by
  intro F
  rw [moduleDirectImage_map_app]
  exact evaluateDirectImageSection_map g.geometric (F.map e) p s

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The factor comparison evaluates the direct image of any semilinear arrow pointwise. -/
theorem moduleDirectImageFactor_eval (g : RingedToposMorphism B R) :
    let P := (ringedInverseImage g.geometric).obj B
    let g₀ : RingedToposMorphism B P := ⟨g.geometric, 𝟙 _⟩
    let L := SheafOfModules.restrictScalars.{w}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map g.structureMap)
    let F := SheafOfModules.toSheaf (ringCatSheaf P) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    let G := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    ∃ j : L ⋙ moduleDirectImage g₀ ⟶ moduleDirectImage g,
      ∀ (M : SheafOfModules.{w} (ringCatSheaf P)) (N : SheafOfModules.{w} (ringCatSheaf R))
        (e : M ⟶ L.obj N) (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (s : ((moduleDirectImage g₀).obj M).val.obj (op V)),
        evaluateDirectImageSection (F := G.obj N) g.geometric p
          ((((moduleDirectImage g₀).map e ≫ j.app N).val.app (op V)) s) =
        e.val.app (op U) (evaluateDirectImageSection (F := F.obj M) g.geometric p s) := by
  intro P g₀ L F G
  obtain ⟨j,hj⟩ := moduleDirectImageFactor g
  refine ⟨j, ?_⟩
  intro M N e V U p s
  rw [Stacks.Root.SheafOfModules.comp_val_app_apply]
  refine (congrArg (evaluateDirectImageSection (F := G.obj N) g.geometric p)
    (hj N (op V) (((moduleDirectImage g₀).map e).val.app (op V) s))).trans ?_
  exact moduleDirectImage_evaluate_map g₀ e p s

/-- Transport an arrow into a composite diagram across a natural transformation. -/
theorem whiskerFactor_app {I C D E : Type*} [Category* I] [Category* C] [Category* D]
    [Category* E] {X : I ⥤ C} {Y : I ⥤ D} {L : D ⥤ C} (F : C ⥤ E) {G : D ⥤ E}
    (e : X ⟶ Y ⋙ L) (j : L ⋙ F ⟶ G) :
    ∃ d : X ⋙ F ⟶ Y ⋙ G, ∀ i, d.app i = F.map (e.app i) ≫ j.app (Y.obj i) :=
  ⟨Functor.whiskerRight e F ≫ Functor.whiskerLeft Y j, fun _ => rfl⟩

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Evaluation of a direct image of a semilinear map is pointwise. -/
theorem moduleDirectImageFactor_map (g : RingedToposMorphism B R) :
    let P := (ringedInverseImage g.geometric).obj B
    let g₀ : RingedToposMorphism B P := ⟨g.geometric, 𝟙 _⟩
    let L := SheafOfModules.restrictScalars.{w}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map g.structureMap)
    let F := SheafOfModules.toSheaf (ringCatSheaf P) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    let G := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    ∀ (X : SimplicialObject (SheafOfModules.{w} (ringCatSheaf P)))
      (Y : SimplicialObject (SheafOfModules.{w} (ringCatSheaf R))) (e : X ⟶ Y ⋙ L),
    ∃ d : X ⋙ moduleDirectImage g₀ ⟶ Y ⋙ moduleDirectImage g,
      ∀ (i : SimplexCategoryᵒᵖ) (V : C) (U : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (s : ((moduleDirectImage g₀).obj (X.obj i)).val.obj (op V)),
      evaluateDirectImageSection (F := G.obj (Y.obj i)) g.geometric p ((d.app i).val.app (op V) s) =
        (e.app i).val.app (op U) (evaluateDirectImageSection (F := F.obj (X.obj i)) g.geometric p s) := by
  intro P g₀ L F G X Y e
  obtain ⟨j, hj⟩ := moduleDirectImageFactor_eval g
  obtain ⟨d, hd⟩ := whiskerFactor_app (moduleDirectImage g₀) e j
  refine ⟨d, ?_⟩
  intro i V U p s
  rw [hd i]
  exact hj (X.obj i) (Y.obj i) (e.app i) V U p s

/-- Factor the pullback comparison through the ordinary simplicial cotangent
map for the inverse image, then change the augmentation ring. -/
theorem exists_cotangentTowerPullbackComparison (t : A ⟶ B) (g : RingedToposMorphism B R) :
    ∃ κ, IsCotangentTowerPullbackComparison t g κ := by
  let P := (ringedInverseImage g.geometric).obj B
  let g₀ : RingedToposMorphism B P := ⟨g.geometric, 𝟙 _⟩
  let a := (ringedInverseImage g.geometric).map t
  let Y := towerFirstSimplicial t g
  obtain ⟨ℓ, e, hn, hc, he, hv⟩ := towerFirstSimplicialMap t g
  obtain ⟨k, hk, _⟩ := ringedToposCotangentSimplicialMap_exists t a g₀ (𝟙 _)
    ((Category.comp_id a).trans (Category.id_comp a).symm)
  obtain ⟨d, hd⟩ := moduleDirectImageFactor_map g (cotangentSimplicialModuleOfSheafMap a) Y e
  refine ⟨k ≫ d, ℓ, hn, hc, he, ?_⟩
  intro n V U p x G α β y Q
  let i := op (SimplexCategory.mk n)
  let s := (k.app i).val.app (op V) (cotangentSheafGenerator t n V x)
  have hv' := hv n U y
  have hk' := hk n V U p x
  refine (hd i V U p s).trans (Eq.trans ?_ hv')
  exact congrArg (fun z => (e.app i).val.app (op U) z) hk'

variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]

/-- The first tower term admits its canonical derived pullback comparison. -/
theorem exists_cotangentTowerPullbackDerivedMap (t : A ⟶ B) (g : RingedToposMorphism B R) :
    ∃ ζ, IsCotangentTowerPullbackDerivedMap t g ζ := by
  obtain ⟨κ, hκ⟩ := exists_cotangentTowerPullbackComparison t g
  exact ⟨cotangentTowerPullbackDerivedMap t g κ, κ, hκ, rfl⟩

end HodgeAtoms.Stack
