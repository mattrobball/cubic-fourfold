module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction
import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.NaiveCotangentSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The two marked lines compared by the contraction differential, in the module
category over the commutative structure sheaf. No cartesian hypothesis is needed. -/
theorem forgettingCartier_lines
    {Y : SmoothProjectiveComplexVariety} {n m : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    {hN : IsDeligneMumford (stableMapDMRealization Y m β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (r : StableMapMarkedCotangentPresentation Y m β hN)
    (q : StackInGroupoids.Hom (stableMapDMRealization Y m β).X (stableMapDMRealization Y n β).X)
    (i : Fin n) (j : Fin m) :
    let toComm := SheafOfModules.restrictScalars.{1}
      (structureSheafComparison (stableMapDMRealization Y m β).X).hom
    toComm.obj (rationalSectionPullbackTarget q hN hM
        (stableMapPsiPowerCotangentModule Y n β hM p i)) =
      (dmModulePullback q hM hN).obj (stackSectionCotangentModule hM p.hU p.π (p.σ i)) ∧
    toComm.obj (stableMapPsiPowerCotangentModule Y m β hN r j) =
      stackSectionCotangentModule hN r.hU r.π (r.σ j) := by
  have cancel (X : StackInGroupoids.{0}) :
      SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv ⋙
        SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom = 𝟭 _ := by
    rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.hom_inv_id]
    rfl
  dsimp only
  constructor
  · have h1 : (SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (stableMapDMRealization Y n β).X).hom).obj
        (stableMapPsiPowerCotangentModule Y n β hM p i) =
        stackSectionCotangentModule hM p.hU p.π (p.σ i) := by
      rw [stableMapPsiPowerCotangentModule_def, ← Functor.comp_obj, cancel, Functor.id_obj]
    unfold rationalSectionPullbackTarget
    rw [h1, ← Functor.comp_obj, cancel, Functor.id_obj, dmModulePullback_def]
  · rw [stableMapPsiPowerCotangentModule_def, ← Functor.comp_obj, cancel, Functor.id_obj]

end HodgeAtoms.Stack
