module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
public import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroGenerators
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_stage
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_source
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_witness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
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

/-- The first tower comparison and the ordinary transfer both factor through the ordinary inverse image resolution with changed augmentation, by maps of augmented algebras. -/
@[blueprint "HodgeAtoms.Stack.towerLeftTransferLifts"]
theorem towerLeftTransferLifts (t : A ⟶ B) (g : RingedToposMorphism B R)
    (κ : CotangentTowerPullbackMap t g) (hκ : IsCotangentTowerPullbackComparison t g κ) :
    let a := (ringedInverseImage g.geometric).map t
    let b := g.structureMap
    let S := presheafCotangentAugmentedStages a.hom ⋙
      Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
    let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    ∃ (u : cotangentSimplicialModuleOfSheafMap t ⟶ ((S ⋙ F) ⋙ Sh) ⋙ moduleDirectImage g)
      (i : S ⟶ towerStages a.hom b.hom ⋙ towerLeftAug a.hom b.hom)
      (j : S ⟶ presheafCotangentAugmentedStages (a.hom ≫ b.hom)),
      κ = u ≫ Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight i F) Sh) (moduleDirectImage g) ∧
      (ringedToposCotangentSimplicialMap_exists t (a ≫ b) g (𝟙 _) (Category.id_comp _).symm).choose =
        u ≫ Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight j F) Sh) (moduleDirectImage g) := by
  intro a b S Sh F
  obtain ⟨ℓ, hn, hc, he, hv⟩ := (IsCotangentTowerPullbackComparison_iff t g κ).mp hκ
  let Y := towerStages a.hom b.hom
  let Z := Y ⋙ towerLeftAug a.hom b.hom
  let f : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom) := Under.homMk b.hom rfl
  let i : S ⟶ Z := {
    app n := Over.homMk (Under.homMk (ℓ n) (hc n)) (by
      apply Under.UnderMorphism.ext
      change ℓ n ≫ (Y.obj n).hom.left.right ≫ b.hom =
        (presheafCotangentAugmentedStages a.hom |>.obj n).hom.right ≫ b.hom
      rw [← Category.assoc, he])
    naturality := fun n m θ => Over.OverMorphism.ext (Under.UnderMorphism.ext (hn θ)) }
  let T := presheafCotangentAugmentedStages (a.hom ≫ b.hom)
  let r := (resolution _).map f
  let j : S ⟶ T := {
    app n := Over.homMk (r.left.app n) (NatTrans.congr_app r.w n)
    naturality := fun n m θ => Over.OverMorphism.ext (r.left.naturality θ) }
  obtain ⟨v, h⟩ := towerLeftSource_transfer t g
  refine ⟨v, i, j, ?_, ?_⟩
  · apply towerLeftSource_ext t g (Z := towerFirstSimplicial t g)
    intro n V U p x G
    exact (hv n V U p x).trans (h Z i n V U p x).symm
  · let H := ringedToposCotangentSimplicialMap_exists t (a ≫ b) g (𝟙 _) (Category.id_comp _).symm
    symm
    apply H.choose_spec.2
    intro n V U p x G α β
    refine (h T j n V U p x).trans ?_
    rw [cotangentSheafGenerator_eq]
    let P := (ringedInverseImage g.geometric).obj B
    let β₀ := cotangentPulledBackRingSections g.geometric (𝟙 P) p
    let y := (stageEquiv a.hom (op U) (n+1)).symm
      (TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj.obj (op V)) _ (B.obj.obj (op V)) _ (t.hom.app (op V)).hom.toAlgebra)
        (C := @CommAlgCat.of _ _ (P.obj.obj (op U)) _ (a.hom.app (op U)).hom.toAlgebra) α β₀ (n+1) (stageEquiv t.hom (op V) (n+1) x))
    have hb : β = (b.hom.app (op U)).hom.comp β₀ := by
      ext z
      have hz := cotangentPulledBackRingSections_comp g.geometric (𝟙 P) b V U p z
      rw [Category.id_comp] at hz
      exact hz
    have hy : (j.app (op (SimplexCategory.mk n))).left.right.app (op U) y =
        (stageEquiv (a.hom ≫ b.hom) (op U) (n+1)).symm
          (TauCeti.PolynomialResolution.map
            (B := @CommAlgCat.of (A.obj.obj (op V)) _ (B.obj.obj (op V)) _ (t.hom.app (op V)).hom.toAlgebra)
            (C := @CommAlgCat.of _ _ (R.obj.obj (op U)) _ ((a.hom ≫ b.hom).app (op U)).hom.toAlgebra) α β (n+1) (stageEquiv t.hom (op V) (n+1) x)) := by
      apply (RingEquiv.eq_symm_apply _).mpr
      refine (towerStageEquiv_naturality a.hom b.hom U n y).trans ?_
      unfold y
      rw [RingEquiv.apply_symm_apply]
      have hm := TauCeti.PolynomialResolution.map_comp
        (B := @CommAlgCat.of (A.obj.obj (op V)) _ (B.obj.obj (op V)) _ (t.hom.app (op V)).hom.toAlgebra)
        (C := @CommAlgCat.of _ _ (P.obj.obj (op U)) _ (a.hom.app (op U)).hom.toAlgebra)
        (D := @CommAlgCat.of _ _ (R.obj.obj (op U)) _ ((a.hom ≫ b.hom).app (op U)).hom.toAlgebra)
        α β₀ (RingHom.id _) (b.hom.app (op U)).hom (n+1)
      rw [RingHom.id_comp, ← hb] at hm
      exact RingHom.congr_fun hm.symm _
    let Q := T.obj (op (SimplexCategory.mk n))
    exact congrArg (fun z : Q.left.right.obj (op U) =>
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
        (augmentedModule Q)).app (op U) (generator Q (op U) z)) hy
end HodgeAtoms.Stack
