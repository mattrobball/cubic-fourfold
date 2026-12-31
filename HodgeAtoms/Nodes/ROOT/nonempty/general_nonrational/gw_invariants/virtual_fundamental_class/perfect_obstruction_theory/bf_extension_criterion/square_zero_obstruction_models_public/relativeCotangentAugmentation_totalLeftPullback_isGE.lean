module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_total_left_pullback_qc_equivalence
import StacksFrontier.Algebra.Homology.DerivedCategory.RightTExactCohomologyClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable

public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The total left derived pullback along the ringed augmentation of a smooth
Čech presentation of a Deligne–Mumford stack preserves complexes with
cohomology only in degrees at least `1`: the ordinary module pullback along
the augmentation is exact, so the total pullback is the derived functor it
induces, and an exact functor preserves lower cohomological bounds. -/
theorem relativeCotangentAugmentation_totalLeftPullback_isGE
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (a : SmoothAtlas Y.toSchPseudofunctor)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech Y hY.isAlgebraicStack a))))]
    (N : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))))
    (hN : N.IsGE 1) :
    let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) a hY
    let S := SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 Y.toSchPseudofunctor) a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack
        (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack
        (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) a n).1.2))
    ((Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing Y.toSchPseudofunctor)
      S ε').obj N).IsGE 1 := by
  intro ε' S
  have hflat := relativeCotangentAugmentation_flat hY.isAlgebraicStack
    (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) a hY
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map ε'.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app (ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := _) (K := _) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  have hex := (Sheaf.modulePullback_preserves_flat
    (structureSheafCommRing Y.toSchPseudofunctor) S ε').2 hflat
  haveI : Limits.PreservesFiniteLimits (Sheaf.modulePullback
      (structureSheafCommRing Y.toSchPseudofunctor) S ε') := hex.1
  haveI : Limits.PreservesFiniteColimits (Sheaf.modulePullback
      (structureSheafCommRing Y.toSchPseudofunctor) S ε') := hex.2
  haveI : (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
      S ε').Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing Y.toSchPseudofunctor) S ε').choose
  obtain ⟨eLF⟩ := stacks08F4TotalLeftPullbackIsoMapDerivedCategory
    (structureSheafCommRing Y.toSchPseudofunctor) S ε'
    (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor) S ε') (Iso.refl _)
  haveI : N.IsGE 1 := hN
  have hmap := Stacks.DerivedCategory.isGE_mapDerivedCategory_obj
    (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor) S ε') N 1
  apply (DerivedCategory.isGE_iff _ 1).mpr
  intro i hi
  exact Limits.IsZero.of_iso ((DerivedCategory.isGE_iff _ 1).mp hmap i hi)
    ((DerivedCategory.homologyFunctor _ i).mapIso (eLF.app N))

end HodgeAtoms.Stack
