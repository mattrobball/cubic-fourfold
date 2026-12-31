module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeDmCotangentModulePullback_faithful
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
universe u

local notation "SmallSheaf" X:max =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

local notation "EtaleRing" X:max =>
  ringCatSheaf (SmallSheaf X)

set_option hygiene false in
set_option quotPrecheck false in
/-- The structure sheaf of the total small étale site of the Čech presentation. -/
local notation "CechSheaf" X:max hX:max a:max =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X))
        (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X))
        (stackIdentity_isRepresentable X) a n).1.2))

local notation "CechRing" X:max hX:max a:max =>
  ringCatSheaf (CechSheaf X hX a)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Pullback to the Čech presentation reflects epimorphisms on cohomology. -/
@[blueprint "HodgeAtoms.Stack.relativeCotangentAugmentation_reflectsEpiHomology"]
theorem relativeCotangentAugmentation_reflectsEpiHomology
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (a : SmoothAtlas X.toSchPseudofunctor)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (CechRing X hX a))]
    (i : ℤ) {V Z : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing X))} (π : V ⟶ Z) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a hX
    let L := ringedToposTotalLeftPullback (SmallSheaf X) (CechSheaf X hX a) ε
    Epi ((DerivedCategory.homologyFunctor _ i).map (L.map π)) →
      Epi ((DerivedCategory.homologyFunctor _ i).map π) := by
  intro ε L h
  have hflat := relativeCotangentAugmentation_flat hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX
  dsimp only at hflat
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map ε.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app
      (ringCatSheaf (CechSheaf X hX a))
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  let : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := _) (K := _) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  have hex := (Sheaf.modulePullback_preserves_flat (SmallSheaf X) (CechSheaf X hX a) ε).2 hflat
  have : Limits.PreservesFiniteLimits (modulePullback (SmallSheaf X) (CechSheaf X hX a) ε) :=
    hex.1
  have : Limits.PreservesFiniteColimits (modulePullback (SmallSheaf X) (CechSheaf X hX a) ε) :=
    hex.2
  let F := modulePullback (SmallSheaf X) (CechSheaf X hX a) ε
  have : F.Faithful := relativeDmCotangentModulePullback_faithful hX a
  let : F.Additive := Classical.choose (modulePullback_preserves_kflat_and_quasi_iso _ _ ε)
  obtain ⟨hIso, _⟩ := (ringedToposTotalLeftPullback_structures
    (SmallSheaf X) (CechSheaf X hX a) ε).2.2
  let e : F.mapDerivedCategory ≅ L := @asIso _ _ _ _ _ hIso
  let t := Functor.isoWhiskerRight e.symm (DerivedCategory.homologyFunctor _ i) ≪≫
    F.mapDerivedCategoryCompHomologyFunctorIso i
  apply F.epi_of_epi_map
  change Epi ((DerivedCategory.homologyFunctor _ i ⋙ F).map π)
  have : Epi ((L ⋙ DerivedCategory.homologyFunctor _ i).map π) := h
  refine @epi_of_epi _ _ _ _ _ (t.hom.app V) _ ?_
  rw [← t.hom.naturality]
  infer_instance

end HodgeAtoms.Stack
