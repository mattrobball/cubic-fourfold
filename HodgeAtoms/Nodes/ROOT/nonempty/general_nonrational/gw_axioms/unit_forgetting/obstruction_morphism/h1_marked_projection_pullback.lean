module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a marked curve presentation with the underlying stable
family commutes with the first projection after restriction. -/
theorem forgettingMarkedProjectionPullback
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (.of ℂ)
    let M := (degreeStableMapProperty Y n β).fullsubcategory
    ∀ (p : M ⟶ prestableCurveStack n S)
      (mp : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies n S ≅
        degreeForgetfulMorphism Y n β)
      (T U : Over S) (f : U ⟶ T) (η : M.obj ⟨op T⟩),
      let η' := (M.map f.op.toLoc).toFunctor.obj η
      let X := familyOf ((p.app ⟨op T⟩).toFunctor.obj η)
      let P := (p.naturality f.op.toLoc).hom.toNatTrans.app η
      let b := ((mp.hom.as.app ⟨op T⟩).toNatTrans.app η).hom.iso.hom.1.left.hom
      let b' := ((mp.hom.as.app ⟨op U⟩).toNatTrans.app η').hom.iso.hom.1.left.hom
      (familyHom P).left.hom ≫ pullback.fst X.space.hom.hom (yoneda.map f.left) ≫ b =
        b' ≫ yoneda.map (pullback.fst η.obj.of.obj.curve.toBase f.left) := by
  have := degreeStableMapProperty_isClosed Y n β
  intro S M p mp T U f η η' X P b b'
  let q := degreeForgetfulMorphism Y n β
  let G := (Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)
  let F := η.obj.of.obj.curve
  let a := f.op.toLoc
  let m := (mp.hom.as.app ⟨op T⟩).toNatTrans.app η
  let L := liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies n S
  have h := modification_naturality_app mp.hom.as a η
  have hL : ((L.naturality a).hom.toNatTrans.app η).hom.iso.hom.1.left.hom =
      (familyHom P).left.hom := by
    dsimp only [L]
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    change _ ≫ 𝟙 _ = _
    have he : ((liftStrongTrans.{1} p).naturality a).hom.toNatTrans.app η = ULift.up P := by
      rw [liftStrongTrans_naturality, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
        PrelaxFunctor.map₂Iso_hom]
      simp only [Cat.Hom₂.comp_app, catULift_mapComp_inv_app, catULift_mapComp_hom_app,
        catULift_map₂_app, Category.comp_id]
      exact Category.id_comp _
    rw [Category.comp_id, he]
    rfl
  have hq : ((q.naturality a).hom.toNatTrans.app η).hom.iso.hom.1.left.hom ≫
      pullback.fst (yoneda.map F.toBase) (yoneda.map f.left) =
      yoneda.map (pullback.fst F.toBase f.left) :=
    PreservesPullback.iso_hom_fst yoneda F.toBase f.left
  have hp : ((G.map a).toFunctor.map m).hom.iso.hom.1.left.hom ≫
      pullback.fst (yoneda.map F.toBase) (yoneda.map f.left) =
      pullback.fst X.space.hom.hom (yoneda.map f.left) ≫ b :=
    pullback.lift_fst _ _ _
  have he : b' ≫ ((q.naturality a).hom.toNatTrans.app η).hom.iso.hom.1.left.hom =
      ((L.naturality a).hom.toNatTrans.app η).hom.iso.hom.1.left.hom ≫
        ((G.map a).toFunctor.map m).hom.iso.hom.1.left.hom :=
    congrArg (fun u => u.hom.iso.hom.1.left.hom) h
  rw [← hp, ← hL, ← Category.assoc, ← he, Category.assoc, hq]

end HodgeAtoms.Stack
