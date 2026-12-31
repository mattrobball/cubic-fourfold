module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
import HodgeAtoms.Nodes.«def».qrr_flow.grr.stable_point_iso
import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.vertical_slice_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "D(" Y "," n "," β ")" => (degreeStableMapProperty Y n β).fullsubcategory


local notation "d(" F "," n "," β "," s ")" => (actualStabilizationStableRange F n β s).2.val
local notation "inc(" F "," n "," β ")" => Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty F n β).ι
local notation "red(" F "," n "," β "," s ")" =>
  Pseudofunctor.CoGrothendieck.map d(F,n,β,s).1 ⋙ inc(F,n,β)
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
local notation "Fam(" Y "," n ")" => Pseudofunctor.CoGrothendieck
  (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)

/-- The contraction of the first marking commutes with arrows in the total category of degree families. -/
theorem qrrForgetNatural (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (h : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let u := d(Y,n,β,h)
    ∀ {z w : D(Y,n+1,β).CoGrothendieck} (f : z ⟶ w),
      u.2.2.2 z.base z.fiber ≫ markedMapCurveMap (red(Y,n,β,h).map f) =
        markedMapCurveMap (inc(Y,n+1,β).map f) ≫ u.2.2.2 w.base w.fiber := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n + 1) β
  have := degreeStableMapProperty_isClosed Y (n + 1 - 1) β
  obtain ⟨fib, bc⟩ := actualStabilizationStableRange_naturality Y n β h
  intro u z w f
  have step1 := fib.naturality z.base f.fiber
  have step2 := (bc.compatible_iff w.base z.base f.base
    (Cat.Hom.toNatIso (u.1.naturality f.base.op.toLoc))).mpr rfl w.fiber
  dsimp only at step2
  rw [markedMapCurveMap_eq, markedMapCurveMap_eq]
  simp only [Functor.comp_map, Functor.comp_obj,
    Pseudofunctor.CoGrothendieck.map_map_fiber,
    Pseudofunctor.ObjectProperty.ι_naturality, Iso.refl_hom, Cat.Hom.toNatTrans_id,
    NatTrans.id_app]
  erw [Category.comp_id, Category.comp_id]
  calc u.2.2.2 z.base z.fiber ≫
        ((((u.1.app ⟨op z.base⟩).toFunctor.map f.fiber).hom.iso.hom.hom.curve.hom ≫
          ((Cat.Hom.toNatIso (u.1.naturality f.base.op.toLoc)).app
            w.fiber).hom.hom.iso.hom.hom.curve.hom) ≫
        pullback.fst (((u.1.app ⟨op w.base⟩).toFunctor.obj
          w.fiber).obj.of.obj.curve.toBase) f.base.left)
      = (f.fiber.hom.iso.hom.hom.curve.hom ≫
          u.2.2.2 z.base (((degreeStableMapProperty Y (n + 1)
            β).fullsubcategory.map f.base.op.toLoc).toFunctor.obj w.fiber)) ≫
        (((Cat.Hom.toNatIso (u.1.naturality f.base.op.toLoc)).app
          w.fiber).hom.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (((u.1.app ⟨op w.base⟩).toFunctor.obj
          w.fiber).obj.of.obj.curve.toBase) f.base.left) := by
        have h := congrArg (· ≫ (((Cat.Hom.toNatIso (u.1.naturality
            f.base.op.toLoc)).app w.fiber).hom.hom.iso.hom.hom.curve.hom ≫
          pullback.fst (((u.1.app ⟨op w.base⟩).toFunctor.obj
            w.fiber).obj.of.obj.curve.toBase) f.base.left)) step1
        simp only [Category.assoc] at h ⊢
        exact h
    _ = f.fiber.hom.iso.hom.hom.curve.hom ≫
          (u.2.2.2 z.base (((degreeStableMapProperty Y (n + 1)
              β).fullsubcategory.map f.base.op.toLoc).toFunctor.obj w.fiber) ≫
            (((Cat.Hom.toNatIso (u.1.naturality f.base.op.toLoc)).app
              w.fiber).hom.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (((u.1.app ⟨op w.base⟩).toFunctor.obj
              w.fiber).obj.of.obj.curve.toBase) f.base.left)) := by
        simp only [Category.assoc]
    _ = f.fiber.hom.iso.hom.hom.curve.hom ≫
          (pullback.map w.fiber.obj.of.obj.curve.toBase
              (Over.Hom.left f.base)
            (((u.1.app ⟨op w.base⟩).toFunctor.obj
              w.fiber).obj.of.obj.curve.toBase) (Over.Hom.left f.base)
            (u.2.2.2 w.base w.fiber) (𝟙 _) (𝟙 _) (by
              obtain ⟨hbase, _⟩ := fib.fiber w.base w.fiber
              simpa using hbase.symm) (by simp) ≫
            pullback.fst (((u.1.app ⟨op w.base⟩).toFunctor.obj
              w.fiber).obj.of.obj.curve.toBase) f.base.left) :=
        congrArg (f.fiber.hom.iso.hom.hom.curve.hom ≫ ·)
          (by
            have h := congrArg (· ≫ pullback.fst
              (((u.1.app ⟨op w.base⟩).toFunctor.obj
                w.fiber).obj.of.obj.curve.toBase) f.base.left) step2
            simp only [Category.assoc] at h ⊢
            exact h)
    _ = f.fiber.hom.iso.hom.hom.curve.hom ≫
          (pullback.fst w.fiber.obj.of.obj.curve.toBase (Over.Hom.left f.base) ≫
            u.2.2.2 w.base w.fiber) :=
        congrArg (f.fiber.hom.iso.hom.hom.curve.hom ≫ ·) (pullback.lift_fst _ _ _)
    _ = (f.fiber.hom.iso.hom.hom.curve.hom ≫
          pullback.fst w.fiber.obj.of.obj.curve.toBase (Over.Hom.left f.base)) ≫
          u.2.2.2 w.base w.fiber := (Category.assoc _ _ _).symm

end HodgeAtoms
