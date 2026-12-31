module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_square
public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

section

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]


variable {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')
  (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')

set_option quotPrecheck false

/-- The sectionwise maps on augmented algebras give a simplicial map
on the sheafified differential modules with prescribed generator values. -/
theorem bigJFixed_augmented_simplicial
    (P : SimplicialObject (Over (Under.mk φ.hom)))
    (P' : SimplicialObject (Over (Under.mk φ'.hom))) :
    let Y (V : C) : Sheaf J (Type w) := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
    ∀ (stageMap : ∀ (n : SimplexCategoryᵒᵖ), ∀ {V : C} {U : D}, (g.geometric.L.obj (Y V)).obj.obj (op U) →
      (P.obj n).left.right.obj (op V) →+* (P'.obj n).left.right.obj (op U))
    (_h_stageMap_nat : ∀ n {V : C} {U U' : D} (v : U' ⟶ U)
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (x : (P.obj n).left.right.obj (op V)),
      stageMap n ((g.geometric.L.obj (Y V)).obj.map v.op p) x =
        (P'.obj n).left.right.map v.op (stageMap n p x))
    (_h_stageMap_map : ∀ n {V V' : C} (u : V' ⟶ V) {U : D}
      (p' : (g.geometric.L.obj (Y V')).obj.obj (op U)) (x : (P.obj n).left.right.obj (op V)),
      stageMap n p' ((P.obj n).left.right.map u.op x) =
        stageMap n ((g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map u))).hom.app (op U) p') x)
    (_h_stageMap_aug : ∀ n {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (x : (P.obj n).left.right.obj (op V)),
      (P'.obj n).hom.right.app (op U) (stageMap n p x) =
        cotangentPulledBackRingSections g.geometric g.structureMap p ((P.obj n).hom.right.app (op V) x))
    (_h_stageMap_alg : ∀ n {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (r : A.obj.obj (op V)),
      stageMap n p ((P.obj n).left.hom.app (op V) r) =
        (P'.obj n).left.hom.app (op U) (cotangentPulledBackRingSections g.geometric a p r))
    (_hn : ∀ {m n} (θ : m ⟶ n) {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (x : (P.obj m).left.right.obj (op V)),
      stageMap n p ((P.map θ).left.right.app (op V) x) =
        (P'.map θ).left.right.app (op U) (stageMap m p x)),
    let H := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf B).obj)
    let H' := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf B').obj)
    let S := P ⋙ PresheafCotangent.augmentedDifferentials φ.hom ⋙ H
    let S' := P' ⋙ PresheafCotangent.augmentedDifferentials φ'.hom ⋙ H'
    ∃ k : S ⟶ S' ⋙ Sheaf.moduleDirectImage g,
      ∀ n (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (x : (P.obj n).left.right.obj (op V)),
        let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
          sheafCompose K (forget AddCommGrpCat.{w})
        let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit
        let η' := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B').obj)).unit
        evaluateDirectImageSection (F := F.obj (S'.obj n)) g.geometric p
          ((k.app n).val.app (op V) ((η.app (PresheafCotangent.augmentedModule (P.obj n))).app (op V)
            (PresheafCotangent.generator (P.obj n) (op V) x))) =
          (η'.app (PresheafCotangent.augmentedModule (P'.obj n))).app (op U)
            (PresheafCotangent.generator (P'.obj n) (op U) (stageMap n p x)) := by
  intro Y t hn hm he hc ht H H' S S'
  choose k hk using fun n => bigJFixed_augmented_degree φ φ' g a (P.obj n) (P'.obj n)
    (t n) (hn n) (hm n) (he n) (hc n)
  refine ⟨{ app := k, naturality := ?_ }, hk⟩
  intro m n θ
  refine bigJFixed_augmented_square φ φ' g (P.map θ) (P'.map θ) (k m) (k n)
    (fun V U p x => t m p x) (hk m) ?_
  intro V U p x
  rw [← ht θ p x]
  exact hk n V U p _

end
end HodgeAtoms.Stack
