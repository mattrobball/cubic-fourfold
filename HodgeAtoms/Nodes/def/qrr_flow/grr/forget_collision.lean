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
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_postcomp.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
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
set_option linter.style.haveILetI false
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

set_option cleanup.letToHave false in
/-- For a family in the image of a marked section the contracted extra mark agrees with the retained section. -/
theorem qrrForgetCollision (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (h : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let u := d(Y,n,β,h)
    ∀ (i : Fin n) (s : ForgettingMarkedSection Y n β h i)
      (z : M(Y,n+1,β).X.toSchPseudofunctor.CoGrothendieck),
      (s.hom.left.app ⟨op z.base⟩).toFunctor.essImage z.fiber →
      let v := (sliceExtensionTotalComparison D(Y,n+1,β)).obj z
      v.fiber.obj.of.obj.curve.marking 0 ≫ u.2.2.2 v.base v.fiber =
        v.fiber.obj.of.obj.curve.marking i.succ ≫ u.2.2.2 v.base v.fiber := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n + 1) β
  intro u i s z hz
  obtain ⟨a, ⟨ea⟩⟩ := hz
  refine (exists_inclFibre_obj_eq (F := D(Y, n, β)) a).elim fun g hg => hg.elim fun ξ hg => ?_
  refine (exists_inclFibre_obj_eq (F := D(Y, n + 1, β)) z.fiber).elim fun gz hgz => hgz.elim fun ζ hgz => ?_
  obtain ⟨η, ⟨e2⟩, -, eq0⟩ := qrrSectionSlice Y n β h i s (Over.mk g) ξ
  intro v
  have hv : v = z.fiber.1 := rfl
  have hv2 : v = ⟨Over.mk gz, ζ⟩ := by
    rw [hv, ← hgz]
    rfl
  clear_value v
  rw [hv2]
  have eξ : (inclFibre (F := D(Y, n, β)) z.base g).obj ξ =
      SliceExtension.mk (F := D(Y, n, β)) g ξ := rfl
  have eη : (inclFibre (F := D(Y, n + 1, β)) z.base g).obj η =
      SliceExtension.mk (F := D(Y, n + 1, β)) g η := rfl
  have step : (inclFibre (F := D(Y, n + 1, β)) z.base g).obj η ≅ z.fiber :=
    eqToIso eη ≪≫ e2.symm ≪≫
      ((s.hom.left.app ⟨op (Over.mk g).left⟩).toFunctor.mapIso (eqToIso eξ.symm)) ≪≫
      ((s.hom.left.app ⟨op z.base⟩).toFunctor.mapIso (eqToIso hg)) ≪≫ ea
  have hg2 : g = gz := eq_of_inclFibre_iso (step ≪≫ eqToIso hgz.symm)
  subst gz
  have φ : η ≅ ζ :=
    (inclFibre (F := D(Y, n + 1, β)) z.base g).preimageIso (step ≪≫ eqToIso hgz.symm)
  show ζ.obj.of.obj.curve.marking 0 ≫ u.2.2.2 (Over.mk g) ζ =
    ζ.obj.of.obj.curve.marking i.succ ≫ u.2.2.2 (Over.mk g) ζ
  have := degreeStableMapProperty_isClosed Y (n + 1 - 1) β
  obtain ⟨fib, -⟩ := actualStabilizationStableRange_naturality Y n β h
  obtain ⟨-, -, hsucc, -⟩ := fib.fiber (Over.mk g) η
  have hsucc' : η.obj.of.obj.curve.marking i.succ ≫ u.2.2.2 (Over.mk g) η =
      ((u.1.app ⟨op (Over.mk g)⟩).toFunctor.obj η).obj.of.obj.curve.marking i :=
    hsucc i
  have hnat : u.2.2.2 (Over.mk g) ζ ≫
        (((u.1.app ⟨op (Over.mk g)⟩).toFunctor.map φ.inv).hom.iso.hom.hom.curve.hom) =
      φ.inv.hom.iso.hom.hom.curve.hom ≫ u.2.2.2 (Over.mk g) η :=
    fib.naturality (Over.mk g) φ.inv
  haveI : IsIso
      (((u.1.app ⟨op (Over.mk g)⟩).toFunctor.map φ.inv).hom.iso.hom.hom.curve.hom) := by
    infer_instance
  apply (cancel_mono
    (((u.1.app ⟨op (Over.mk g)⟩).toFunctor.map φ.inv).hom.iso.hom.hom.curve.hom)).mp
  rw [Category.assoc, Category.assoc, hnat,
    ← Category.assoc (ζ.obj.of.obj.curve.marking 0) _ _,
    ← Category.assoc (ζ.obj.of.obj.curve.marking i.succ) _ _,
    φ.inv.hom.iso.hom.hom.curve.marking_comp_hom 0,
    φ.inv.hom.iso.hom.hom.curve.marking_comp_hom i.succ, eq0, hsucc']

end HodgeAtoms
