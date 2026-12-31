module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

/-- At the `b`-th marked section of a marked cotangent presentation, the `eU`-image of the
fibre inclusion of the `b`-th universal section of a stable-map fibre is isomorphic to the
universe lift of the `b`-th marked section applied to the fibre inclusion. -/
theorem markedCotangent_lift_mark
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (b : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩ :=
      ((universalSections Y n β b).app ⟨op (Over.mk g)⟩).toFunctor.obj
        (ULiftHom.objUp.{1,1} η)
    Nonempty ((p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
      ULiftHom.objUp.{1,1}
        (((p.σ b).app ⟨op T⟩).toFunctor.obj
          ((inclFibre (F := M₀) T g).obj η))) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩ :=
    ((universalSections Y n β b).app ⟨op (Over.mk g)⟩).toFunctor.obj
      (ULiftHom.objUp.{1,1} η)
  have hiU : (p.iU.app ⟨op (Over.mk g)⟩).toFunctor =
      inclFibre (F := (tautologicalCurve Y n β).1) T g :=
    p.isSliceInclusion_iU.1 (Over.mk g)
  obtain ⟨σ', hσheq, hσne⟩ := p.exists_section_iso b
  let abs := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
  let M := (stableMapDMRealization Y n β).X
  let hMabs : sliceExtension M₀ = M.toSchPseudofunctor := congrArg sliceExtension rfl
  have hσb : p.jM ≫ abs.whiskerLeft (liftStrongTrans.{1} σ') ≅
      universalSections Y n β b ≫ (p.iU ≫ abs.whiskerLeft p.eU) :=
    Classical.choice hσne
  let e1 : (p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
      ((p.jM ≫ abs.whiskerLeft (liftStrongTrans.{1} σ')).app
          ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} η) :=
    (p.eU.app ⟨op T⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun F => F.obj x) hiU.symm)) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hσb ⟨op (Over.mk g)⟩)).symm.app
        (ULiftHom.objUp.{1,1} η)
  let eM := Classical.choose p.exists_jM_iso_liftStrongTrans
  have hiM : (p.iM.app ⟨op (Over.mk g)⟩).toFunctor =
      inclFibre (F := M₀) T g :=
    p.isSliceInclusion_iM.1 (Over.mk g)
  have hObj : ((liftStrongTrans.{1} p.iM).app ⟨op (Over.mk g)⟩).toFunctor.obj
        (ULiftHom.objUp.{1,1} η) =
      ULiftHom.objUp.{1,1} ((inclFibre (F := M₀) T g).obj η) := by
    rw [liftStrongTrans_app, catULift_map_toFunctor]
    change ULiftHom.objUp.{1,1} ((p.iM.app ⟨op (Over.mk g)⟩).toFunctor.obj η) =
      ULiftHom.objUp.{1,1} ((inclFibre (F := M₀) T g).obj η)
    exact congrArg (fun F => ULiftHom.objUp.{1,1} (F.obj η)) hiM
  let eJM : ((p.jM.app ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} η)) ≅
      ULiftHom.objUp.{1,1} ((inclFibre (F := M₀) T g).obj η) :=
    (Cat.Hom.toNatIso (eM ⟨op (Over.mk g)⟩)).app (ULiftHom.objUp.{1,1} η) ≪≫
      eqToIso hObj
  have hAB : ((p.jM ≫ abs.whiskerLeft (liftStrongTrans.{1} σ')).app
          ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} η) =
      ((liftStrongTrans.{1} σ').app ⟨op T⟩).toFunctor.obj
        ((p.jM.app ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} η)) := by
    dsimp only [abs, CategoryTheory.Functor.toPseudofunctor_obj,
      CategoryTheory.Functor.op_obj, CategoryTheory.Over.forget_obj,
      CategoryTheory.Over.mk_left]
    rw [Pseudofunctor.StrongTrans.comp_app, Pseudofunctor.whiskerLeft_app,
      CategoryTheory.Cat.Hom.comp_obj]
    rfl
  have hLiftσ' : ((liftStrongTrans.{1} σ').app ⟨op T⟩).toFunctor.obj
        (ULiftHom.objUp.{1,1} ((inclFibre (F := M₀) T g).obj η)) =
      ULiftHom.objUp.{1,1}
        ((σ'.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η)) := by
    rw [liftStrongTrans_app, catULift_map_toFunctor]
    change ULiftHom.objUp.{1,1}
        ((σ'.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η)) = _
    rfl
  have hLift : ((liftStrongTrans.{1} σ').app ⟨op T⟩).toFunctor.obj
        (ULiftHom.objUp.{1,1} ((inclFibre (F := M₀) T g).obj η)) =
      ULiftHom.objUp.{1,1}
        (((p.σ b).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η)) := by
    rw [hLiftσ']
    cases hMabs
    cases hσheq
    rfl
  let eu : (p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
      ULiftHom.objUp.{1,1}
        (((p.σ b).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η)) :=
    e1 ≪≫ eqToIso hAB ≪≫
      ((liftStrongTrans.{1} σ').app ⟨op T⟩).toFunctor.mapIso eJM ≪≫ eqToIso hLift
  exact ⟨eu⟩

end HodgeAtoms.Stack
