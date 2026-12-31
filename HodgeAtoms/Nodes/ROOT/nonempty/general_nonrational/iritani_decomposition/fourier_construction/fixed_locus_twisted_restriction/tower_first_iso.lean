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
import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_assembly.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_source
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_witness.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.over_prism
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.variables.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.first.api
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


/-- Any two endomorphisms of the polynomial resolution over its augmentation
induce the same derived map after change of augmentation and differentials. -/
theorem bigJFixed_tower_realization {A P : Sheaf K CommRingCat.{w}} (a : A ⟶ P) (b : P ⟶ R) :
    let S := presheafCotangentAugmentedStages a.hom
    let F := Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom)) ⋙
      augmentedDifferentials (a.hom ≫ b.hom)
    let L := towerCochainFunctor R ⋙ DerivedCategory.Q
    ∀ i j : S ⟶ S, L.map (Functor.whiskerRight i F) = L.map (Functor.whiskerRight j F) := by
  intro S F L i j
  let G := (Adjunction.adjunctionOfEquivLeft (homEquiv A.obj) (homEquiv_natural A.obj)).toComonad
  have h : ∀ f g : S ⋙ Over.map (𝟙 (Under.mk a.hom)) ⟶ S,
      Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g :=
    comonadResolutionOverHomotopy G (𝟙 (Under.mk a.hom))
  rw [Over.mapId_eq] at h
  exact towerCochainMap_homotopy (R := R) F i j (h i j)

open AlgebraicTopology

/-- The derived first-term comparison is independent of the polynomial lift. -/
theorem bigJFixed_tower_first_unique (t : A ⟶ B) (g : RingedToposMorphism B R)
    (ζ ζ₀ : (ringedToposTotalLeftPullback B R g).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)) ⟶
      DerivedCategory.Q.obj
        (cotangentTowerRow ((ringedInverseImage g.geometric).map t) g.structureMap).X₁) :
    IsCotangentTowerPullbackDerivedMap t g ζ → IsCotangentTowerPullbackDerivedMap t g ζ₀ → ζ = ζ₀ := by
  intro hζ h₀
  let a := (ringedInverseImage g.geometric).map t
  let b := g.structureMap
  let S := presheafCotangentAugmentedStages a.hom
  let H := Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
  let Y := towerStages a.hom b.hom
  let Z := Y ⋙ towerLeftAug a.hom b.hom
  let D₀ := augmentedDifferentials (a.hom ≫ b.hom)
  let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
  let W := ((S ⋙ H) ⋙ D₀) ⋙ Sh
  obtain ⟨u, hu⟩ := towerLeftSource_transfer t g
  obtain ⟨r, ir, hr⟩ := towerLeftComparisonIso a.hom b.hom
  have hR (n) : r.app n ≫ (Y.obj n).hom.left = (S.obj n).hom := (eq_of_heq (hr n)).symm
  let j : S ⋙ H ⟶ Z := {
    app n := Over.homMk (r.app n) (by
      change r.app n ≫ (Y.obj n).hom.left ≫ _ = (S.obj n).hom ≫ _
      rw [← Category.assoc, hR]
      rfl)
    naturality := fun n m θ => Over.OverMorphism.ext (r.naturality θ) }
  let L := alternatingFaceMapComplex (SheafOfModules.{w} (ringCatSheaf R)) ⋙
    ComplexShape.embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q
  let F := modulePullback B R g
  let adj := (modulePullbackDirectImageAdjunction B R g).whiskerRight SimplexCategoryᵒᵖ
  let _ : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B R g).choose
  let S₀ := cotangentSimplicialModuleOfSheafMap t
  let v : S₀ ⋙ F ⟶ W := (adj.homEquiv S₀ W).symm u
  let E := alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let X := (alternatingFaceMapComplex _).obj S₀
  let N := ComplexShape.embeddingDownNat.extendFunctor (SheafOfModules.{w} (ringCatSheaf R))
  let r₀ := (HomologicalComplex.mapExtendCanonicalIso F X ComplexShape.embeddingDownNat).hom ≫
    N.map (E.app S₀).hom
  let φ := (ringedToposPullbackCochainComparison B R g).app
    (cotangentCochainComplexOfSheafMap.{w} t) ≫ DerivedCategory.Q.map r₀ ≫ L.map v
  let J₀ := Functor.whiskerRight (Functor.whiskerRight j D₀) Sh
  have fac (κ : CotangentTowerPullbackMap t g) (hκ : IsCotangentTowerPullbackComparison t g κ) :
      cotangentTowerPullbackDerivedMap t g κ = φ ≫ L.map J₀ := by
    obtain ⟨ℓ, hn, hc, he, hv⟩ := (IsCotangentTowerPullbackComparison_iff t g κ).mp hκ
    let l : S ⋙ Over.forget _ ⟶ Y ⋙ Over.forget _ ⋙ Arrow.leftFunc := {
      app n := Under.homMk (ℓ n) (hc n)
      naturality := fun n m θ => Under.UnderMorphism.ext (hn θ) }
    let q : Y ⋙ Over.forget _ ⋙ Arrow.leftFunc ⟶ S ⋙ Over.forget _ := inv r
    have hq (n) : (l.app n ≫ q.app n) ≫ r.app n = l.app n := by
      exact (Category.assoc _ _ _).trans ((congrArg (l.app n ≫ ·) ((asIso r).inv_hom_id_app n)).trans (Category.comp_id _))
    let d : S ⟶ S := {
      app n := Over.homMk (l.app n ≫ q.app n) (by
        refine (congrArg ((l.app n ≫ q.app n) ≫ ·) (hR n).symm).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ (Y.obj n).hom.left) (hq n)).trans ?_
        exact Under.UnderMorphism.ext (he n))
      naturality := fun n m θ => Over.OverMorphism.ext ((l ≫ q).naturality θ) }
    let i := Functor.whiskerRight d H ≫ j
    let I := Functor.whiskerRight (Functor.whiskerRight i D₀) Sh
    have hi : κ = u ≫ Functor.whiskerRight I (moduleDirectImage g) := by
      apply towerLeftSource_ext t g (Z := towerFirstSimplicial t g)
      intro n V U p x G
      have eq (m) : (i.app m).left.right = ℓ m := by
        exact congrArg (fun k : (S.obj m).left ⟶ (Y.obj m).left.left => k.right) (hq m)
      refine (hv n V U p x).trans (Eq.trans ?_ (hu Z i n V U p x).symm)
      rw [eq]
      rfl
    have e : L.map I = L.map J₀ := by
      let M := (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj D₀ ⋙ towerCochainFunctor R ⋙ DerivedCategory.Q
      have e₀ : M.map (Functor.whiskerRight d H) = M.map (𝟙 (S ⋙ H)) :=
        bigJFixed_tower_realization a b d (𝟙 S)
      change M.map (Functor.whiskerRight d H ≫ j) = M.map j
      rw [M.map_comp, e₀, M.map_id, Category.id_comp]
    rw [← e, hi]
    rw [cotangentTowerPullbackDerivedMap_eq]
    dsimp only
    erw [adj.homEquiv_naturality_right_symm u I]
    dsimp only [φ, L, r₀, v, Functor.comp_map]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  obtain ⟨κ, hκ, rfl⟩ := (IsCotangentTowerPullbackDerivedMap_iff t g ζ).mp hζ
  obtain ⟨κ₀, hκ₀, rfl⟩ := (IsCotangentTowerPullbackDerivedMap_iff t g ζ₀).mp h₀
  rw [fac κ hκ, fac κ₀ hκ₀]

/-- Every first-term tower comparison is invertible in the derived category,
independently of the chosen lift on the polynomial resolution. -/
theorem bigJFixed_tower_first_iso (t : A ⟶ B) (g : RingedToposMorphism B R)
    (ζ : (ringedToposTotalLeftPullback B R g).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)) ⟶
      DerivedCategory.Q.obj
        (cotangentTowerRow ((ringedInverseImage g.geometric).map t) g.structureMap).X₁) :
    IsCotangentTowerPullbackDerivedMap t g ζ → IsIso ζ := by
  intro hζ
  obtain ⟨ζ₀, h₀, hIso⟩ := exists_cotangentTowerPullbackDerivedIso t g
  rw [bigJFixed_tower_first_unique t g ζ ζ₀ hζ h₀]
  exact hIso

end HodgeAtoms.Stack
