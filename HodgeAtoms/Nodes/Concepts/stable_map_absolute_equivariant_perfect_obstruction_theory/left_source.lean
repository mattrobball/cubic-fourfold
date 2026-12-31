module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
public import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroGenerators
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.kappa.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coeff.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_variable_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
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
/-- Maps from the simplicial cotangent module into a direct image are determined by the evaluations of the images of polynomial generators. -/
@[blueprint "HodgeAtoms.Stack.towerLeftSource_ext"]
theorem towerLeftSource_ext (t : A ⟶ B) (g : RingedToposMorphism B R)
    {Z : SimplicialObject (SheafOfModules.{w} (ringCatSheaf R))}
    (f f' : cotangentSimplicialModuleOfSheafMap t ⟶ Z ⋙ moduleDirectImage g)
    (he : ∀ (n : ℕ) (V : C) (U : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : ((presheafCotangentAugmentedStages (Sheaf.homEquiv t)).obj
        (op (SimplexCategory.mk n))).left.right.obj (op V)),
      let G := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})
      evaluateDirectImageSection (F := G.obj (Z.obj (op (SimplexCategory.mk n)))) g.geometric p
        ((f.app (op (SimplexCategory.mk n))).val.app (op V) (cotangentSheafGenerator t n V x)) =
      evaluateDirectImageSection (F := G.obj (Z.obj (op (SimplexCategory.mk n)))) g.geometric p
        ((f'.app (op (SimplexCategory.mk n))).val.app (op V) (cotangentSheafGenerator t n V x))) :
    f = f' := by
  apply NatTrans.ext
  funext i
  rw [show i = op (SimplexCategory.mk i.unop.len) by rw [SimplexCategory.mk_len]]
  generalize i.unop.len = n
  let j := op (SimplexCategory.mk n)
  obtain ⟨e, h⟩ := cotangentVariableDifferentials t n ((moduleDirectImage g).obj (Z.obj j))
  apply e.injective
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  rw [h _ V.unop, h _ V.unop]
  let G := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  exact evaluateDirectImageSection_ext g.geometric (F := G.obj (Z.obj j)) (V := V.unop)
    (fun U p => he n V.unop U p _)

/-- The ordinary inverse image resolution with changed augmentation receives a simplicial cotangent transfer natural on generators under all further maps of augmented algebras. -/
@[blueprint "HodgeAtoms.Stack.towerLeftSource_transfer"]
theorem towerLeftSource_transfer (t : A ⟶ B) (g : RingedToposMorphism B R) :
    let a := (ringedInverseImage g.geometric).map t
    let b := g.structureMap
    let S := presheafCotangentAugmentedStages a.hom ⋙
      Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
    let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    ∃ (u : cotangentSimplicialModuleOfSheafMap t ⟶ ((S ⋙ F) ⋙ Sh) ⋙ moduleDirectImage g),
      ∀ (Z : SimplicialObject (Over (Under.mk (a.hom ≫ b.hom)))) (j : S ⟶ Z),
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
      let i := op (SimplexCategory.mk n)
      let z := Functor.whiskerRight (Functor.whiskerRight j F) Sh
      evaluateDirectImageSection (F := G.obj (((Z ⋙ F) ⋙ Sh).obj i)) g.geometric p
        (((u ≫ Functor.whiskerRight z (moduleDirectImage g)).app i).val.app (op V)
          (cotangentSheafGenerator t n V x)) =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          (augmentedModule (Z.obj i))).app (op U)
          (generator (Z.obj i) (op U) ((j.app i).left.right.app (op U) y)) := by
  intro a b S Sh F
  let X := presheafCotangentAugmentedStages a.hom
  let P := (ringedInverseImage g.geometric).obj B
  let g₀ : RingedToposMorphism B P := ⟨g.geometric, 𝟙 _⟩
  obtain ⟨f, hf⟩ := augmentedDifferentials_changeAugmentation a.hom b.hom X S (fun n => 𝟙 _)
    (fun {_ _} θ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun n => Category.id_comp _) (fun n => Category.comp_id _)
  obtain ⟨e, he⟩ := sheafifyRestrictScalarsMap
    ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map b)
    (X ⋙ augmentedDifferentials a.hom) (S ⋙ F) f
  obtain ⟨k, hk, _⟩ := ringedToposCotangentSimplicialMap_exists t a g₀ (𝟙 _)
    ((Category.comp_id a).trans (Category.id_comp a).symm)
  obtain ⟨d, hd⟩ := moduleDirectImageFactor_map g (cotangentSimplicialModuleOfSheafMap a)
    ((S ⋙ F) ⋙ Sh) e
  refine ⟨k ≫ d, ?_⟩
  intro Z j n V U p x G α β y i z
  let s := (k.app i).val.app (op V) (cotangentSheafGenerator t n V x)
  refine (moduleDirectImage_evaluate_map g (z.app i) p ((d.app i).val.app (op V) s)).trans ?_
  refine (congrArg (fun r => (z.app i).val.app (op U) r) (hd i V U p s)).trans ?_
  have hv : (e.app i).val.app (op U) (cotangentSheafGenerator a n U y) =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
        (augmentedModule (S.obj i))).app (op U) (generator (S.obj i) (op U) y) := by
    rw [cotangentSheafGenerator_eq]
    refine (he i (op U) (generator (X.obj i) (op U) y)).trans ?_
    exact congrArg (fun r : (augmentedModule (S.obj i)).obj (op U) =>
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
        (augmentedModule (S.obj i))).app (op U) r) (hf i (op U) y)
  refine (congrArg (fun r => (z.app i).val.app (op U) r)
    ((congrArg (fun r => (e.app i).val.app (op U) r) (hk n V U p x)).trans hv)).trans ?_
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
  let m := F.map (j.app i)
  have hn := congrArg (fun r => r.app (op U) (generator (S.obj i) (op U) y)) (η.naturality m)
  refine hn.symm.trans ?_
  exact congrArg (fun r : (augmentedModule (Z.obj i)).obj (op U) =>
    (η.app (augmentedModule (Z.obj i))).app (op U) r)
    (augmentedModuleMap_generator (j.app i) (op U) y)

end HodgeAtoms.Stack
