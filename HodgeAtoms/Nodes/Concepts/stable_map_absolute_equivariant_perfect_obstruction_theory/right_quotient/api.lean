module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule.api

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.prism_cochain.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_prism.api

public noncomputable section
open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false

/-- The comparison with any relative resolution lift agrees in the derived category
with projection to the tower quotient followed by its comparison. -/
theorem towerMiddleQuotient {E : Type u} [SmallCategory E]
    {J : GrothendieckTopology E} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    (a : A ⟶ P) (b : P ⟶ R)
    (c : towerStages a.hom b.hom ⋙ towerRightAug a.hom b.hom ⟶
      presheafCotangentAugmentedStages (a.hom ≫ b.hom))
    (r : (cotangentTowerRow a b).X₃ ⟶ cotangentCochainComplexOfSheafMap b)
    (hr : IsCotangentTowerComparison a b r)
    (u₀ : presheafCotangentAugmentedStages (a.hom ≫ b.hom) ⟶
      presheafCotangentAugmentedStages b.hom ⋙ Over.post (Under.map a.hom))
    (v : presheafCotangentSimplicialModule (a.hom ≫ b.hom) ⟶
      presheafCotangentSimplicialModule b.hom)
    (hv : ∀ n U x, (v.app n).app U
        (generator ((presheafCotangentAugmentedStages (a.hom ≫ b.hom)).obj n) U x) =
      generator ((presheafCotangentAugmentedStages b.hom).obj n) U
        ((u₀.app n).left.right.app U x)) :
    DerivedCategory.Q.map (towerMiddleCochainMap a b c) ≫
        DerivedCategory.Q.map ((towerCochainFunctor R).map v) =
      DerivedCategory.Q.map (cotangentTowerRow a b).g ≫ DerivedCategory.Q.map r := by
  obtain ⟨ψ, w, hn, he, hc, hw, hgr⟩ := hr
  let Y := towerStages a.hom b.hom
  let Z := presheafCotangentAugmentedStages b.hom
  let T := towerRightAug a.hom b.hom
  let X := Y ⋙ T
  let W := Z ⋙ Over.post (Under.map a.hom)
  let D := augmentedDifferentials (a.hom ≫ b.hom)
  have ha (n) : (X.obj n).left.hom ≫ ψ n = a.hom ≫ (Z.obj n).left.hom := by
    change (Y.obj n).left.right.hom ≫ ψ n = _
    rw [← Under.w (Y.obj n).left.hom, Category.assoc, hc, ← Category.assoc,
      Under.w (Y.obj n).hom.left]
    rfl
  let j : X ⟶ W := {
    app n := Over.homMk (Under.homMk (ψ n) (ha n)) (Under.UnderMorphism.ext (he n))
    naturality := fun _ _ θ => Over.OverMorphism.ext (Under.UnderMorphism.ext (hn θ)) }
  obtain ⟨d, hd⟩ := augmentedDifferentials_changeBase a.hom b.hom W Z
    (fun n => 𝟙 (Z.obj n).left.right)
    (fun θ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun n => Category.id_comp _) (fun n => Category.comp_id _)
  have factor (L : SimplicialObject (Over (Under.mk (a.hom ≫ b.hom))))
      (k : L ⟶ W) (z : L ⋙ D ⟶ Z ⋙ augmentedDifferentials b.hom)
      (hz : ∀ n U x, (z.app n).app U (generator (L.obj n) U x) =
        generator (Z.obj n) U ((k.app n).left.right.app U x)) :
      z = Functor.whiskerRight k D ≫ d := by
    ext1 n
    apply augmentedModule_hom_ext (L.obj n) (M := augmentedModule (Z.obj n))
    intro U x
    change (z.app n).app U (generator (L.obj n) U x) =
      (d.app n).app U ((augmentedModuleMap (k.app n)).app U (generator (L.obj n) U x))
    rw [hz, augmentedModuleMap_generator, hd]
    rfl
  have e := towerCochainFunctor_homotopy R D (towerRightAug_homotopy a.hom b.hom (c ≫ u₀) j)
  have ev := factor _ u₀ v hv
  have ew := factor _ j w hw
  let M := towerCochainFunctor R
  change DerivedCategory.Q.map (M.map (Functor.whiskerRight c D)) ≫
      DerivedCategory.Q.map (M.map v) = _
  rw [← DerivedCategory.Q.map_comp (cotangentTowerRow a b).g, hgr, ev, ew,
    M.map_comp, DerivedCategory.Q.map_comp,  (towerCochainFunctor R).map_comp, DerivedCategory.Q.map_comp, ← Category.assoc,
    ← DerivedCategory.Q.map_comp, ← M.map_comp]
  have comp : Functor.whiskerRight c D ≫ Functor.whiskerRight u₀ D =
      Functor.whiskerRight (c ≫ u₀) D :=
    (((Functor.whiskeringRight _ _ _).obj D).map_comp c u₀).symm
  rw [comp]
  exact congrArg (fun k => k ≫ DerivedCategory.Q.map (M.map d)) e

end HodgeAtoms.Stack
