module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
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

/-- For a marked cotangent presentation of the tautological curve, there is a projection
π0 on the slice extension of the fixed-degree moduli pseudofunctor, tightly equal to the
presented projection, together with fibrewise projection comparison isomorphisms for all marks. -/
theorem markedCotangent_projIso
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∃ π0 : p.U.toSchPseudofunctor ⟶ sliceExtension M₀,
      HEq π0 p.π ∧
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        Nonempty (@Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
          ((π0.app ⟨op T.left⟩).toFunctor.obj
            (ULiftHom.objDown.{1,1} ((p.eU.app ⟨op T.left⟩).toFunctor.obj
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x))))
          ((inclFibre (F := M₀) T.left T.hom).obj (ULiftHom.objDown.{1,1} x.fst))) := by
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  obtain ⟨π0, hπ0heq, hπ0iso⟩ := p.exists_projection_iso
  refine ⟨π0, hπ0heq, ?_⟩
  intro T x
  let hπ := Classical.choice hπ0iso
  have hiU : (p.iU.app ⟨op T⟩).toFunctor =
      inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom :=
    p.isSliceInclusion_iU.1 T
  let u1 := (p.eU.app ⟨op T.left⟩).toFunctor.obj ((p.iU.app ⟨op T⟩).toFunctor.obj x)
  let u2 := (p.eU.app ⟨op T.left⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x)
  have hu : u1 = u2 :=
    congrArg (fun F => (p.eU.app ⟨op T.left⟩).toFunctor.obj (F.obj x)) hiU
  have h1 : (((p.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p.eU) ≫
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (liftStrongTrans.{1} π0)).app ⟨op T⟩).toFunctor.obj x =
      ULiftHom.objUp.{1,1}
        ((π0.app ⟨op T.left⟩).toFunctor.obj (ULiftHom.objDown.{1,1} u2)) := by
    have hstep : (((p.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p.eU) ≫
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (liftStrongTrans.{1} π0)).app ⟨op T⟩).toFunctor.obj x =
        ((liftStrongTrans.{1} π0).app ⟨op T.left⟩).toFunctor.obj u1 := rfl
    rw [hstep, hu]
    rfl
  let η := ULiftHom.objDown.{1,1} x.fst
  let eM := Classical.choose p.exists_jM_iso_liftStrongTrans
  have hiM : (p.iM.app ⟨op T⟩).toFunctor =
      inclFibre (F := M₀) T.left T.hom := p.isSliceInclusion_iM.1 T
  have hObj : ((liftStrongTrans.{1} p.iM).app ⟨op T⟩).toFunctor.obj
        (ULiftHom.objUp.{1,1} η) =
      ULiftHom.objUp.{1,1} ((inclFibre (F := M₀) T.left T.hom).obj η) := by
    rw [liftStrongTrans_app, catULift_map_toFunctor]
    change ULiftHom.objUp.{1,1} ((p.iM.app ⟨op T⟩).toFunctor.obj η) =
      ULiftHom.objUp.{1,1} ((inclFibre (F := M₀) T.left T.hom).obj η)
    exact congrArg (fun F => ULiftHom.objUp.{1,1} (F.obj η)) hiM
  let eJM : ((p.jM.app ⟨op T⟩).toFunctor.obj (ULiftHom.objUp.{1,1} η)) ≅
      ULiftHom.objUp.{1,1} ((inclFibre (F := M₀) T.left T.hom).obj η) :=
    (Cat.Hom.toNatIso (eM ⟨op T⟩)).app (ULiftHom.objUp.{1,1} η) ≪≫ eqToIso hObj
  let e1 : ULiftHom.objUp.{1,1}
        ((π0.app ⟨op T.left⟩).toFunctor.obj (ULiftHom.objDown.{1,1} u2)) ≅
      ((p.jM.app ⟨op T⟩).toFunctor.obj x.fst) :=
    (eqToIso h1).symm ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hπ ⟨op T⟩)).app x
  let e2 := e1 ≪≫ eJM
  refine ⟨{
    hom := e2.hom.down
    inv := e2.inv.down
    hom_inv_id := congrArg ULift.down e2.hom_inv_id
    inv_hom_id := congrArg ULift.down e2.inv_hom_id }⟩

end HodgeAtoms.Stack
