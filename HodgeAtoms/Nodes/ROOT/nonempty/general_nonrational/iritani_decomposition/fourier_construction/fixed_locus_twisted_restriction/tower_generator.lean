module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_first_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.over_prism
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_source
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_witness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_variable_differentials
public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

section
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
set_option backward.isDefEq.respectTransparency false
open PresheafCotangent PresheafPolynomial

/-- A prescribed simplicial lift over the augmentation gives the comparison
whose value on each polynomial generator is that lift. -/
theorem bigJFixed_tower_lift_prescribed (t : A ⟶ B) (g : RingedToposMorphism B R) :
  let a := (ringedInverseImage g.geometric).map t
  let b := g.structureMap
  let Y := towerStages a.hom b.hom
  let S := presheafCotangentAugmentedStages a.hom
  ∀ (ℓ : ∀ n, (S.obj n).left.right ⟶ (Y.obj n).left.left.right),
    (∀ {n m} (θ : n ⟶ m), (S.map θ).left.right ≫ ℓ m = ℓ n ≫ (Y.map θ).left.left.right) →
    (∀ n, (S.obj n).left.hom ≫ ℓ n = (Y.obj n).left.left.hom) →
    (∀ n, ℓ n ≫ (Y.obj n).hom.left.right = (S.obj n).hom.right) →
    ∃ κ : CotangentTowerPullbackMap t g, IsCotangentTowerPullbackComparison t g κ ∧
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
            ((ℓ (op (SimplexCategory.mk n))).app (op U) y)) := by
  intro a b Y S ℓ hn hc he
  let H := Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
  let Z := Y ⋙ towerLeftAug a.hom b.hom
  let F := augmentedDifferentials (a.hom ≫ b.hom)
  let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
  let i : S ⋙ H ⟶ Z := {
    app n := Over.homMk (Under.homMk (ℓ n) (hc n)) (by
      apply Under.UnderMorphism.ext
      change ℓ n ≫ (Y.obj n).hom.left.right ≫ b.hom = (S.obj n).hom.right ≫ b.hom
      rw [← Category.assoc, he])
    naturality := fun n m θ => Over.OverMorphism.ext (Under.UnderMorphism.ext (hn θ)) }
  obtain ⟨v,h⟩ := towerLeftSource_transfer t g
  let κ := v ≫ Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight i F) Sh)
    (moduleDirectImage g)
  exact ⟨κ, (IsCotangentTowerPullbackComparison_iff t g κ).mpr ⟨ℓ,hn,hc,he,h Z i⟩,h Z i⟩

end

variable {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify H AddCommGrpCat.{1}] [H.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {A B : Sheaf J CommRingCat.{1}} {R : Sheaf K CommRingCat.{1}} {R' : Sheaf H CommRingCat.{1}}
open PresheafCotangent PresheafPolynomial
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Polynomial substitution on the middle nerve composes with the first
comparison to give the first comparison on the outer nerve. -/
theorem bigJFixed_tower_generator
    (t : A ⟶ B) (d : RingedToposMorphism B R) (p : RingedToposMorphism R R')
    (f : RingedToposMorphism B R') (e : RingedToposMorphism.Iso f (d.comp p))
    (k : towerFirstSimplicial t d ⟶ towerFirstSimplicial t f ⋙ moduleDirectImage p) :
    let a := (ringedInverseImage d.geometric).map t
    let a' := (ringedInverseImage f.geometric).map t
    let Y := towerStages a.hom d.structureMap.hom
    let Y' := towerStages a'.hom f.structureMap.hom
    let S := presheafCotangentAugmentedStages a.hom
    let S' := presheafCotangentAugmentedStages a'.hom
    let χ := RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso ≪≫
      RingedToposMorphism.inverseImageCompositionComparison d.geometric p.geometric
    ∀ (ℓ : ∀ n, (S.obj n).left.right ⟶ (Y.obj n).left.left.right)
      (ℓ' : ∀ n, (S'.obj n).left.right ⟶ (Y'.obj n).left.left.right),
    (∀ {n m} (θ : n ⟶ m), (S.map θ).left.right ≫ ℓ m = ℓ n ≫ (Y.map θ).left.left.right) →
    (∀ n, (S.obj n).left.hom ≫ ℓ n = (Y.obj n).left.left.hom) →
    (∀ n, ℓ n ≫ (Y.obj n).hom.left.right = (S.obj n).hom.right) →
    (∀ {n m} (θ : n ⟶ m), (S'.map θ).left.right ≫ ℓ' m = ℓ' n ≫ (Y'.map θ).left.left.right) →
    (∀ n, (S'.obj n).left.hom ≫ ℓ' n = (Y'.obj n).left.left.hom) →
    (∀ n, ℓ' n ≫ (Y'.obj n).hom.left.right = (S'.obj n).hom.right) →
    (∀ (n : ℕ) (V : D) (U : E)
      (pt : (p.geometric.L.obj ((presheafToSheaf K (Type 1)).obj (yoneda.obj V))).obj.obj (op U))
      (x : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op V)),
      let G := SheafOfModules.toSheaf (ringCatSheaf R') ⋙ sheafCompose H (forget AddCommGrpCat.{1})
      let α := cotangentPulledBackRingSections p.geometric (χ.inv.app A) pt
      let β := cotangentPulledBackRingSections p.geometric (χ.inv.app B) pt
      let y := (PresheafPolynomial.stageEquiv a'.hom (op U) (n + 1)).symm
        (TauCeti.PolynomialResolution.map α β (n + 1)
          (PresheafPolynomial.stageEquiv a.hom (op V) (n + 1) x))
      let i := op (SimplexCategory.mk n)
      let Q := (towerLeftAug a.hom d.structureMap.hom).obj (Y.obj i)
      let Q' := (towerLeftAug a'.hom f.structureMap.hom).obj (Y'.obj i)
      evaluateDirectImageSection (F := G.obj ((towerFirstSimplicial t f).obj i)) p.geometric pt
        ((k.app i).val.app (op V)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (augmentedModule Q)).app (op V) (generator Q (op V) ((ℓ i).app (op V) x)))) =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R').obj)).unit.app
          (augmentedModule Q')).app (op U) (generator Q' (op U) ((ℓ' i).app (op U) y))) →
    ∃ (u : CotangentTowerPullbackMap t d) (v : CotangentTowerPullbackMap t f),
      IsCotangentTowerPullbackComparison t d u ∧ IsCotangentTowerPullbackComparison t f v ∧
      u ≫ Functor.whiskerRight k (moduleDirectImage d) ≫
        Functor.whiskerLeft (towerFirstSimplicial t f) (moduleDirectImageCompIso d p).hom ≫
        Functor.whiskerLeft (towerFirstSimplicial t f) (moduleDirectImageTwoIso e).hom = v := by
  intro a a' Y Y' S S' χ ℓ ℓ' hn hc he hn' hc' he' hk
  obtain ⟨u,hu,eu⟩ := bigJFixed_tower_lift_prescribed t d ℓ hn hc he
  obtain ⟨v,hv,ev⟩ := bigJFixed_tower_lift_prescribed t f ℓ' hn' hc' he'
  refine ⟨u,v,hu,hv,?_⟩
  apply towerLeftSource_ext t f (Z := towerFirstSimplicial t f)
  intro n W M ρ x G₀
  apply congrArg (evaluateDirectImageSection (F := G₀.obj ((towerFirstSimplicial t f).obj
    (op (SimplexCategory.mk n)))) f.geometric ρ)
  let j := op (SimplexCategory.mk n)
  let G := SheafOfModules.toSheaf (ringCatSheaf R') ⋙ sheafCompose H (forget AddCommGrpCat.{1})
  let Z := G.obj ((towerFirstSimplicial t f).obj j)
  let G₁ := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose K (forget AddCommGrpCat.{1})
  let y := (u.app j).val.app (op W) (cotangentSheafGenerator t n W x)
  refine bigJFixed_tower_eval_ext d.geometric p.geometric f.geometric e.toGeometricIso
    (F := Z) (V := W) ((d.geometric.R.map (G₁.map (k.app j))).hom.app (op W) y)
    ((v.app j).val.app (op W) (cotangentSheafGenerator t n W x)) ?_
  intro V U σ τ
  erw [evaluateDirectImageSection_map d.geometric (G₁.map (k.app j)) σ y]
  dsimp only [y,j]
  erw [eu n W V σ x,ev n W U _ x]
  erw [hk n V U τ]
  erw [Equiv.apply_symm_apply]
  rw [← RingHom.comp_apply, ← TauCeti.PolynomialResolution.map_comp,
    ← bigJFixed_tower_sections d.geometric p.geometric f.geometric e.toGeometricIso A σ τ,
    ← bigJFixed_tower_sections d.geometric p.geometric f.geometric e.toGeometricIso B σ τ]

end HodgeAtoms.Stack
