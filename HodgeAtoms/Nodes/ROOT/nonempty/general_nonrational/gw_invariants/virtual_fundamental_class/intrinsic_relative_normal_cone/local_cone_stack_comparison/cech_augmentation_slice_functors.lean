module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cech_augmentation_lift_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cech_augmentation_slice_functor_of_lift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Local sections of the smooth Čech augmentation through charts of a given
cover, expressed by pullback functors on modules over the two slices. -/
@[blueprint "cech_augmentation_slice_functors"]
theorem cechAugmentation_sliceFunctors
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (a : SmoothAtlas X.toSchPseudofunctor)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 X.toSchPseudofunctor) a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.2)
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a hX
    let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let S := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)
    let N := (Sheaf.modulePullback _ _ ε).obj M
    ∀ (L : Type (u + 1)) (Y : L → SimplicialSpaceEtaleSite D),
      (SimplicialSpaceEtaleSite.topology D).CoversTop Y →
      ∃ (I : Type (u + 1)) (U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (_ : (etaleTopology X.toSchPseudofunctor).CoversTop U) (j : I → L)
        (T : ∀ i, SheafOfModules.{u + 1} (S.over (Y (j i))) ⥤
          SheafOfModules.{u + 1} (R.over (U i)))
        (_ : ∀ i, PreservesColimitsOfSize.{u + 1, u + 1} (T i))
        (_ : ∀ i, SheafOfModules.unit (R.over (U i)) ≅
          (T i).obj (SheafOfModules.unit (S.over (Y (j i))))),
        Nonempty (∀ i, (T i).obj (N.over (Y (j i))) ≅ M.over (U i)) := by
  dsimp only
  intro L Y hY
  obtain ⟨I, U, hU, j, s, hs⟩ := cechAugmentation_liftCover hX a L Y hY
  have h := fun i => cechAugmentation_sliceFunctor_of_lift hX a M (Y (j i)) (U i) (s i) (hs i)
  choose T hTcol hTunit hTN using h
  exact ⟨I, U, hU, j, T, hTcol, fun i => Classical.choice (hTunit i),
    ⟨fun i => Classical.choice (hTN i)⟩⟩

end HodgeAtoms.Stack
