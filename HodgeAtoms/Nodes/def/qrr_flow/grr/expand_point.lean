module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_curve_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_class
import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.point_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_family
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.shear_api.general.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_point_equiv
import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.section.api
import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.curve_and_fibers.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_point_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_node_points
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
set_option quotPrecheck false
local notation "D(" Y "," n "," β ")" => (degreeStableMapProperty Y n β).fullsubcategory
local notation "d(" F "," n "," β "," s ")" => (actualStabilizationStableRange F n β s).2.val
local notation "Fam(" Y "," n ")" => Pseudofunctor.CoGrothendieck
  (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)

/-- The image of an extra marking in the tautological curve is the contraction of that section on the stabilized family. -/
theorem qrrContractPoint (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (s : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let d := d(Y,n,β,s)
    ∀ (T : Over S₀) (x : D(Y,n+1,β).obj ⟨op T⟩),
      let y := (d.1.app ⟨op T⟩).toFunctor.obj x
      let r := x.obj.of.obj.curve.marking 0 ≫ d.2.2.2 T x
      ∃ hr : r ≫ y.obj.of.obj.curve.toBase = 𝟙 T.left,
        Nonempty ((d.2.2.1.app ⟨op T⟩).toFunctor.obj (ULiftHom.objUp.{1,1} x) ≅
          tautologicalCurvePoint Y n β T (ULiftHom.objUp.{1,1} y) r hr) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro d T x y r
  obtain ⟨θ,hθ⟩ := (actualStabilizationStableRange_curve_and_fibers Y n β s).2.2.1
  obtain ⟨b,_⟩ := (actualStabilizationStableRange_curve_and_fibers Y n β s).2.2.2 T x
  have hr : r ≫ y.obj.of.obj.curve.toBase = 𝟙 T.left := by
    dsimp only [r,y,d]
    rw [Category.assoc,b,PointedPrestableFamily.marking_comp_toBase]
  let u := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op T⟩)).app
    (ULiftHom.objUp.{1,1} x)
  refine ⟨hr,qrrSectionPointIso Y n β T _ (ULiftHom.objUp.{1,1} y) u r hr ?_⟩
  have eq := hθ T x
  rw [← Pseudofunctor.StrongTrans.isoApp_hom θ] at eq
  exact eq

/-- Every section of a stable map over a scheme is represented by an additional marked point after stabilization. -/
theorem qrrExpandPoint (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (s : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let d := d(Y,n,β,s)
    ∀ (T : Over S₀) (y : D(Y,n,β).obj ⟨op T⟩)
      (r : T.left ⟶ y.obj.of.obj.curve.total) (_ : r ≫ y.obj.of.obj.curve.toBase = 𝟙 T.left),
      ∃ (x : D(Y,n+1,β).obj ⟨op T⟩) (e : (d.1.app ⟨op T⟩).toFunctor.obj x ≅ y),
        x.obj.of.obj.curve.marking 0 ≫ d.2.2.2 T x ≫ e.hom.hom.iso.hom.hom.curve.hom = r := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro d T y r hr
  let E := (d.2.2.1.app ⟨op T⟩).toFunctor
  have hE : E.IsEquivalence := (actualStabilizationStableRange_curve_and_fibers Y n β s).2.1 T
  let z := tautologicalCurvePoint Y n β T (ULiftHom.objUp.{1,1} y) r hr
  let x : D(Y,n+1,β).obj ⟨op T⟩ := (ULiftHom.down : ULiftHom.{1} _ ⥤ _).obj (E.objPreimage z)
  obtain ⟨hb,⟨a⟩⟩ := qrrContractPoint Y n β s T x
  obtain ⟨e,he⟩ := (tautologicalCurvePoint_iso_iff Y n β T _ y _ hb r hr).1
    ⟨a.symm ≪≫ E.objObjPreimageIso z⟩
  exact ⟨x,e,(Category.assoc _ _ _).symm.trans he⟩

/-- An isomorphism of stabilized maps carrying the contracted extra point to the other contracted point gives an isomorphism before stabilization. -/
theorem qrrPointReflect (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (s : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let d := d(Y,n,β,s)
    ∀ (T : Over S₀) (x y : D(Y,n+1,β).obj ⟨op T⟩)
      (e : (d.1.app ⟨op T⟩).toFunctor.obj x ≅ (d.1.app ⟨op T⟩).toFunctor.obj y),
      x.obj.of.obj.curve.marking 0 ≫ d.2.2.2 T x ≫ e.hom.hom.iso.hom.hom.curve.hom =
        y.obj.of.obj.curve.marking 0 ≫ d.2.2.2 T y → Nonempty (x ≅ y) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro d T x y e he
  let E := (d.2.2.1.app ⟨op T⟩).toFunctor
  have hE : E.IsEquivalence := (actualStabilizationStableRange_curve_and_fibers Y n β s).2.1 T
  obtain ⟨hb,⟨a⟩⟩ := qrrContractPoint Y n β s T x
  obtain ⟨hc,⟨b⟩⟩ := qrrContractPoint Y n β s T y
  obtain ⟨l⟩ := (tautologicalCurvePoint_iso_iff Y n β T _ _ _ hb _ hc).2
    ⟨e,(Category.assoc _ _ _).trans he⟩
  exact nonempty_iso_of_objUp ⟨E.preimageIso (a ≪≫ l ≪≫ b.symm)⟩

end HodgeAtoms
