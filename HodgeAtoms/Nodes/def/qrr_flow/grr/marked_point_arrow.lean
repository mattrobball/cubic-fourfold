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

/-- A vertical arrow of two stable families on a fixed test scheme comes from a fibre isomorphism with the given curve map. -/
theorem qrrPointArrow (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (T : Scheme.{0}) (t : T ⟶ S₀) (x y : D(Y,n,β).obj ⟨op (Over.mk t)⟩)
      (f : (⟨Over.mk t,x.obj⟩ : Fam(Y,n)) ⟶ ⟨Over.mk t,y.obj⟩),
      f.base = 𝟙 (Over.mk t) →
      ∃ a : x ≅ y, a.hom.hom.iso.hom.hom.curve.hom = markedMapCurveMap f := by
  have := degreeStableMapProperty_isClosed Y n β
  intro T t x y f hf
  obtain ⟨hfull,hfaith⟩ := qrrStableMapFamilyFullyFaithful Y n β
  let C := stableMapFamily Y n β
  let I := inclFibre (F := D(Y,n,β)) T t
  let J := Pseudofunctor.CoGrothendieck.ι M(Y,n,β).X.toSchPseudofunctor T
  let u := C.preimage (X := J.obj (I.obj x)) (Y := J.obj (I.obj y)) f
  have hu : C.map u = f := C.map_preimage _
  have hb : u.base = 𝟙 T := by
    apply stableMapFamily_map_base_eq_id_of_base_left_eqToHom Y n β T
      (x := I.obj x) (y := I.obj y) u (e := rfl)
    rw [hu,hf]; rfl
  obtain ⟨v,hv⟩ := exists_coGrothendieckIota_map_eq_of_base_eq_id
    M(Y,n,β).X.toSchPseudofunctor (x := I.obj x) (y := I.obj y) u hb
  let w := I.preimage (X := x) (Y := y) v
  have hw : I.map w = v := I.map_preimage _
  have := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β (op (Over.mk t))
  have : IsIso w := IsGroupoid.all_isIso _
  refine ⟨asIso w,?_⟩
  have eq := qrrFlowGRRVerticalCurve (Y := Y) (n := n) (β := β) T t x y w
  change markedMapCurveMap (C.map (J.map (I.map w))) = _ at eq
  rw [hw,hv,hu] at eq
  exact eq.symm

/-- A comparison on the left branch and the identity on the right give a vertical map carrying the glued node to the glued node. -/
theorem qrrMarkedGlueArrow {Y : SmoothProjectiveComplexVariety}
    {n m k : ℕ} {i : Fin n} {j : Fin m} {e : OneNodeMarks i j ≃ Fin k}
    {a x : Fam(Y,n)} {b : Fam(Y,m)} {g w : Fam(Y,k)}
    (P : OneNodeGlued i j e a b g) (H : OneNodeGlued i j e x b w)
    (l : a ⟶ x) (h : g.base = w.base)
    (ha : ∃ v, P.baseLeft.hom.left = eqToHom v)
    (hb : ∃ v, P.baseRight.hom.left = eqToHom v)
    (hx : ∃ v, H.baseLeft.hom.left = eqToHom v)
    (hy : ∃ v, H.baseRight.hom.left = eqToHom v)
    (hl : ∃ v, l.base.left = eqToHom v) :
    ∃ f : g ⟶ w, f.base = eqToHom h ∧
      (a.fiber.of.obj.curve.marking i ≫ P.left) ≫ markedMapCurveMap f =
        l.base.left ≫ x.fiber.of.obj.curve.marking i ≫ H.left := by
  obtain ⟨_,pa⟩ := ha
  obtain ⟨_,pb⟩ := hb
  obtain ⟨_,px⟩ := hx
  obtain ⟨_,py⟩ := hy
  obtain ⟨_,pl⟩ := hl
  have ht : (eqToHom h).left = eqToHom (congrArg (fun z => z.left) h) :=
    eqToHom_map (Over.forget S₀) h
  obtain ⟨u,hu,-⟩ := P.arrow H l (𝟙 b) (eqToHom h)
    (by apply Over.OverMorphism.ext; simp only [Over.comp_left,pa,ht,pl,px,eqToHom_trans])
    (by apply Over.OverMorphism.ext; simp only [Over.comp_left,pb,ht,py,eqToHom_trans,
      Pseudofunctor.CoGrothendieck.categoryStruct_id_base,Category.id_comp])
  refine ⟨u,hu.1,?_⟩
  rw [Category.assoc, hu.2.1, ← Category.assoc,(markedMapCurveMap_cartesian l).2.1,Category.assoc]

/-- A tautological point whose section is carried to a prescribed section is isomorphic to the point defined by that section. -/
theorem qrrSectionPointIso (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : Over S₀) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩)
    (y : (D(Y,n,β).comp catULift.{1}).obj ⟨op T⟩)
    (e : x.fst ≅ y) (s : T.left ⟶ y.obj.of.obj.curve.total)
    (hs : s ≫ y.obj.of.obj.curve.toBase = 𝟙 T.left)
    (h : yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
      e.hom.down.hom.iso.hom.hom.curve.hom = s) :
    Nonempty (x ≅ tautologicalCurvePoint Y n β T y s hs) := by
  obtain ⟨a,ha⟩ := tautologicalCurvePoint_section Y n β T y s hs
  refine ⟨(tautologicalCurve_iso_of_point Y n β T x _ (e ≪≫ a.symm) ?_).choose⟩
  apply (cancel_mono a.hom.down.hom.iso.hom.hom.curve.hom).mp
  rw [ha,Category.assoc]
  have eq := congrArg (fun f => f.down.hom.iso.hom.hom.curve.hom)
    (show (e ≪≫ a.symm).hom ≫ a.hom = e.hom by simp)
  exact (congrArg (fun u => yoneda.preimage
    (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫ u) eq).trans h

/-- In the marked curve presentation, an extra-mark family represents the image of its first section under contraction and a chosen fibre isomorphism. -/
theorem qrrMarkedSectionPoint (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (h : β ≠ 0 ∨ 3 ≤ n) {hM : IsDeligneMumford M(Y,n,β).X}
    (W : StableMapMarkedCotangentPresentation Y n β hM)
    (k : M(Y,n+1,β).X.toSchPseudofunctor ⟶ W.U.toSchPseudofunctor)
    (hk : QrrMarkedPointLaw Y n β h W k) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let d := d(Y,n,β,h)
    ∀ (T : Scheme.{0}) (t : T ⟶ S₀) (x : D(Y,n+1,β).obj ⟨op (Over.mk t)⟩)
      (y : D(Y,n,β).obj ⟨op (Over.mk t)⟩)
      (a : (d.1.app ⟨op (Over.mk t)⟩).toFunctor.obj x ≅ y)
      (s : T ⟶ y.obj.of.obj.curve.total) (hs : s ≫ y.obj.of.obj.curve.toBase = 𝟙 T),
      x.obj.of.obj.curve.marking 0 ≫ d.2.2.2 (Over.mk t) x ≫
        a.hom.hom.iso.hom.hom.curve.hom = s →
      Nonempty (@Iso ((W.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) _
        (ULiftHom.objUp.{1,1} ((k.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk
          (F := D(Y,n+1,β)) t x)))
        ((W.eU.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk (F := (tautologicalCurve Y n β).1) t
          (tautologicalCurvePoint Y n β (Over.mk t) (ULiftHom.objUp.{1,1} y) s hs)))) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro d T t x y a s hs ha
  obtain ⟨θ,hθ⟩ := (actualStabilizationStableRange_curve_and_fibers Y n β h).2.2.1
  let z := (d.2.2.1.app ⟨op (Over.mk t)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} x)
  let u := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op (Over.mk t)⟩)).app
    (ULiftHom.objUp.{1,1} x)
  let v := (ULiftHom.up : D(Y,n,β).obj ⟨op (Over.mk t)⟩ ⥤ ULiftHom.{1} _).mapIso a
  have eq := hθ (Over.mk t) x
  rw [← Pseudofunctor.StrongTrans.isoApp_hom θ] at eq
  obtain ⟨l⟩ := qrrSectionPointIso Y n β (Over.mk t) z (ULiftHom.objUp.{1,1} y) (u ≪≫ v) s hs
    (by
      refine Eq.trans (Category.assoc _ _ _).symm ?_
      exact (congrArg (fun f => f ≫ a.hom.hom.iso.hom.hom.curve.hom) eq).trans
        ((Category.assoc _ _ _).trans ha))
  exact ⟨(hk T t x).some ≪≫ (W.eU.app ⟨op T⟩).toFunctor.mapIso
    ((inclFibre (F := (tautologicalCurve Y n β).1) T t).mapIso l)⟩

end HodgeAtoms
