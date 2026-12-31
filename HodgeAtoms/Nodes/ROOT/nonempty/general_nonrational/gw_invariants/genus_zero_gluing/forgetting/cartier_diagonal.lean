module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_atlas
public import Mathlib.CategoryTheory.Comma.Arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.strict_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.contraction_change
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public section
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


open Limits
set_option backward.isDefEq.respectTransparency false in
/-- The diagonal section of the new family and its contracted image
represent the identity and the family contraction, respectively. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_diagonal_section"]
theorem forgettingCartier_diagonal_section
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let B := Over (Spec (.of ℂ))
    let U := (universalCurveEvaluationsAndForgetting Y n β).1
    let U' := (universalCurveEvaluationsAndForgetting Y (n + 1) β).1
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (ρ : U'.1 ⟶ U.1) (θρ : ρ ≫ U.2 ≅ U'.2 ≫ liftStrongTrans.{1} d.1),
      (∀ (T : B) (x : U'.1.obj ⟨op T⟩),
        let y := (ρ.app ⟨op T⟩).toFunctor.obj x
        let secX : T.left ⟶ x.fst.obj.of.obj.curve.total :=
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
        let secY : T.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θρCurve : y.fst.obj.of.obj.curve.total ⟶
            ((d.1.app ⟨op T⟩).toFunctor.obj x.fst).obj.of.obj.curve.total :=
          ((θρ.hom.as.app ⟨op T⟩).toNatTrans.app x).down.hom.iso.hom.hom.curve.hom
        secY ≫ θρCurve = secX ≫ d.2.2.2 T x.fst) →
    let N := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let M := (degreeStableMapProperty Y n β).fullsubcategory
    ∀ (C : B) (η : N.obj ⟨op C⟩),
      let F := η.obj.of.obj
      let ξ := (d.1.app ⟨op C⟩).toFunctor.obj η
      let G := ξ.obj.of.obj
      let T := Over.mk (F.curve.toBase ≫ C.hom)
      let b : T ⟶ C := Over.homMk F.curve.toBase rfl
      ∃ (x : U'.1.obj ⟨op T⟩)
        (φ : x.fst ≅ ((N.comp catULift.{1}).map b.op.toLoc).toFunctor.obj η)
        (ψ : ((ρ.app ⟨op T⟩).toFunctor.obj x).fst ≅
          ((M.comp catULift.{1}).map b.op.toLoc).toFunctor.obj ξ),
        let y := (ρ.app ⟨op T⟩).toFunctor.obj x
        let z := yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
        let w := yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        z ≫ φ.hom.down.hom.iso.hom.hom.curve.hom ≫ pullback.fst F.curve.toBase b.left = 𝟙 _ ∧
        w ≫ ψ.hom.down.hom.iso.hom.hom.curve.hom ≫ pullback.fst G.curve.toBase b.left =
          d.2.2.2 C η := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro B U U' d ρ θρ hρ N M C η F ξ G T b
  let := degreeStableMapProperty_isClosed Y (n+1-1) β
  let η' := (N.map b.op.toLoc).toFunctor.obj η
  let s : T.left ⟶ pullback F.curve.toBase b.left :=
    pullback.lift (𝟙 _) (𝟙 _) (by simp [b])
  obtain ⟨x,h,hx⟩ := exists_obj_of_section_eq Y (n+1) β T η' s (pullback.lift_snd _ _ _)
  let φ := eqToIso h
  let y := (ρ.app ⟨op T⟩).toFunctor.obj x
  let θ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θρ ⟨op T⟩)).app x
  let e := Cat.Hom.toNatIso (d.1.naturality b.op.toLoc)
  let ψ := θ ≪≫ ((liftStrongTrans.{1} d.1).app ⟨op T⟩).toFunctor.mapIso φ ≪≫
    ULiftHom.up.mapIso (e.app η)
  refine ⟨x, φ, ψ, ?_⟩
  intro y' z w
  have hz : z ≫ φ.hom.down.hom.iso.hom.hom.curve.hom ≫ pullback.fst F.curve.toBase b.left =
      𝟙 _ := by
    rw [← Category.assoc]
    exact (congrArg (fun m => m ≫ pullback.fst F.curve.toBase b.left) hx).trans
      (pullback.lift_fst _ _ _)
  refine ⟨hz, ?_⟩
  obtain ⟨fib, bc⟩ := actualStabilizationStableRange_naturality Y n β hStable
  have he := (bc.compatible_iff C T b e).mpr rfl η
  let l := (e.app η).hom.hom.iso.hom.hom.curve.hom
  let k := l ≫ pullback.fst G.curve.toBase b.left
  have hk : d.2.2.2 T η' ≫ k = pullback.fst F.curve.toBase b.left ≫ d.2.2.2 C η := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun m => m ≫ pullback.fst G.curve.toBase b.left) he).trans ?_
    exact pullback.lift_fst _ _ _
  let j := ((d.1.app ⟨op T⟩).toFunctor.map φ.hom.down).hom.iso.hom.hom.curve.hom
  have hj : d.2.2.2 T x.fst ≫ j =
      φ.hom.down.hom.iso.hom.hom.curve.hom ≫ d.2.2.2 T η' := fib.naturality T φ.hom.down
  have hw : w ≫ θ.hom.down.hom.iso.hom.hom.curve.hom = z ≫ d.2.2.2 T x.fst  := by
    have hh : θ.hom = (θρ.hom.as.app ⟨op T⟩).toNatTrans.app x :=
      congrArg (fun m => m.toNatTrans.app x) (Pseudofunctor.StrongTrans.isoApp_hom θρ ⟨op T⟩)
    rw [hh]
    exact hρ T x
  change w ≫ (θ.hom.down.hom.iso.hom.hom.curve.hom ≫ j ≫ l) ≫
    pullback.fst G.curve.toBase b.left = _
  rw [Category.assoc, Category.assoc, ← Category.assoc w, hw]
  change (z ≫ _) ≫ j ≫ k = _
  rw [Category.assoc, ← Category.assoc _ j, hj, Category.assoc, hk,
    ← Category.assoc _ _ (d.2.2.2 C η), ← Category.assoc, hz, Category.id_comp]

end HodgeAtoms.Stack
