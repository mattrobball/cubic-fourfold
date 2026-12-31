module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory
  CartesianMonoidalCategory Functor.LaxMonoidal Opposite PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Sheafified augmented differentials represent derivations along the augmentation, with the indicated generators. -/
theorem augmentedModule_sheafified_universal
    {D : Type w} [SmallCategory.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A S B : Sheaf K CommRingCat.{w}} (α : A ⟶ S) (r : S ⟶ B)
    {c : A.obj ⟶ B.obj} (hc : α.hom ≫ r.hom = c)
    (L : SheafOfModules.{w} (ringCatSheaf B)) :
    let P := Over.mk (Under.homMk r.hom hc : Under.mk α.hom ⟶ Under.mk c)
    ∃ e : ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
        (PresheafCotangent.augmentedModule P) ⟶ L) ≃
      Derivation' ((PresheafOfModules.pushforward.{w} (F := 𝟭 D)
        (R := (ringCatSheaf B).obj)
        (Functor.whiskerRight r.hom (forget₂ CommRingCat RingCat.{w}))).obj L.val) α.hom,
      ∀ f (V : Dᵒᵖ) (x : S.obj.obj V),
        (e f).d x = (f.val.app V)
          (((PresheafOfModules.sheafificationAdjunction.{w} (R := ringCatSheaf B)
            (𝟙 (ringCatSheaf B).obj)).unit.app (PresheafCotangent.augmentedModule P)).app V
              (PresheafCotangent.generator P V x)) := by
  let P := Over.mk (Under.homMk r.hom hc : Under.mk α.hom ⟶ Under.mk c)
  let adjSh := PresheafOfModules.sheafificationAdjunction.{w} (R := ringCatSheaf B)
    (𝟙 (ringCatSheaf B).obj)
  let eId : (PresheafCotangent.augmentedModule P ⟶
        (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf B).obj)).obj L.val) ≃
      (PresheafCotangent.augmentedModule P ⟶ L.val) :=
    Iso.homCongr (Iso.refl _) ((Stacks.PresheafOfModules.restrictScalarsId (ringCatSheaf B).obj).app L.val)
  refine ⟨(adjSh.homEquiv (PresheafCotangent.augmentedModule P) L).trans
    (eId.trans (PresheafCotangent.augmentedModule_derivationEquiv P L.val).choose), ?_⟩
  intro f V x
  let m : PresheafCotangent.augmentedModule P ⟶ L.val :=
    𝟙 _ ≫ adjSh.homEquiv (PresheafCotangent.augmentedModule P) L f ≫
      (Stacks.PresheafOfModules.restrictScalarsId (ringCatSheaf B).obj).hom.app L.val
  exact (PresheafCotangent.augmentedModule_derivationEquiv P L.val).choose_spec m V x

end HodgeAtoms.Stack
