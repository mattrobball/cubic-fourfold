module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction
import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.NaiveCotangentSquare

import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Relative cotangent modules along compatible sections commute with
two-Cartesian change of Deligne-Mumford base. -/
theorem section_cotangent_cartesian
    {M U S P : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hS : IsDeligneMumford S) (hP : IsDeligneMumford P)
    (q : StackInGroupoids.Hom U M) (z : StackInGroupoids.Hom M U)
    (s : StackInGroupoids.Hom S M) (π : StackInGroupoids.Hom P S)
    (g : StackInGroupoids.Hom P U) (cart : IsTwoCartesian g π q s)
    (t : StackInGroupoids.Hom S P) (ht : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := S.toSchPseudofunctor) (G := U.toSchPseudofunctor))
      (t.vcomp g) (s.vcomp z)) :
    Nonempty (stackSectionCotangentModule hS hP π t ≅
      (HodgeAtoms.dmModulePullback s hM hS).obj (stackSectionCotangentModule hM hU q z)) := by
  let ΩU : DifferentialStackModules U :=
    (HodgeAtoms.sheafDifferentialPair
      (inducedEtaleRingedToposMorphism q hM hU).structureMap).1
  let ΩP : DifferentialStackModules P :=
    (HodgeAtoms.sheafDifferentialPair
      (inducedEtaleRingedToposMorphism π hS hP).structureMap).1
  obtain ⟨eΩ, -⟩ :=
    (HodgeAtoms.dmRelativeDifferentialBaseChange hM hU hS hP q π s g cart).exists
  rw [HodgeAtoms.dmModulePullback_def] at eΩ
  have step1 : dmModulePullbackObj hP hS t ΩP ≅
      dmModulePullbackObj hP hS t (dmModulePullbackObj hU hP g ΩU) := by
    have h := (HodgeAtoms.dmModulePullback t hP hS).mapIso eΩ.symm
    rwa [HodgeAtoms.dmModulePullback_def] at h
  have step2 : dmModulePullbackObj hP hS t (dmModulePullbackObj hU hP g ΩU) ≅
      dmModulePullbackObj hU hS (t.vcomp g) ΩU :=
    (dmModulePullbackCompIso hU hP hS g t ΩU).symm
  have step3 : dmModulePullbackObj hU hS (t.vcomp g) ΩU ≅
      dmModulePullbackObj hU hS (s.vcomp z) ΩU :=
    dmModulePullbackTwoIso hU hS ht ΩU
  have step4 : dmModulePullbackObj hU hS (s.vcomp z) ΩU ≅
      dmModulePullbackObj hM hS s (dmModulePullbackObj hU hM z ΩU) :=
    dmModulePullbackCompIso hU hM hS z s ΩU
  rw [stackSectionCotangentModule_eq hM hU q z, stackSectionCotangentModule_eq hS hP π t,
    HodgeAtoms.dmModulePullback_def t, HodgeAtoms.dmModulePullback_def z,
    HodgeAtoms.dmModulePullback_def s]
  exact ⟨step1 ≪≫ step2 ≪≫ step3 ≪≫ step4⟩

/-- Pulling a marked cotangent line back along a map to the moduli stack gives
the cotangent line at the corresponding section of the base changed curve. -/
theorem section_pullback_cotangent
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) (j : Fin n)
    {S P : StackInGroupoids.{0}} (hS : IsDeligneMumford S) (hP : IsDeligneMumford P)
    (s : StackInGroupoids.Hom S (stableMapDMRealization Y n β).X)
    (π : StackInGroupoids.Hom P S) (g : StackInGroupoids.Hom P p.U)
    (cart : IsTwoCartesian g π p.π s)
    (t : StackInGroupoids.Hom S P) (ht : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := S.toSchPseudofunctor) (G := p.U.toSchPseudofunctor))
      (t.vcomp g) (s.vcomp (p.σ j))) :
    Nonempty (rationalSectionPullbackTarget s hS hM
        (stableMapPsiPowerCotangentModule Y n β hM p j) ≅
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison S).inv).obj
        (stackSectionCotangentModule hS hP π t)) := by
  let M := (stableMapDMRealization Y n β).X
  have hcomp : SheafOfModules.restrictScalars.{1} (structureSheafComparison M).inv ⋙
      SheafOfModules.restrictScalars.{1} (structureSheafComparison M).hom = 𝟭 _ := by
    rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.hom_inv_id]
    rfl
  have h1 : (SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (stableMapDMRealization Y n β).X).hom).obj
      (stableMapPsiPowerCotangentModule Y n β hM p j) =
        stackSectionCotangentModule hM p.hU p.π (p.σ j) := by
    rw [stableMapPsiPowerCotangentModule_def, ← Functor.comp_obj, hcomp, Functor.id_obj]
  obtain ⟨e⟩ := section_cotangent_cartesian hM p.hU hS hP p.π (p.σ j) s π g cart t ht
  unfold rationalSectionPullbackTarget
  rw [h1, ← HodgeAtoms.dmModulePullback_def s hM hS]
  exact ⟨(SheafOfModules.restrictScalars.{1} (structureSheafComparison S).inv).mapIso e.symm⟩

end HodgeAtoms.Stack
