module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.curve_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
private theorem forgettingCartier_extra_at_mark
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let Mn1 := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (S : Over (Spec (.of ℂ))) (η : Mn1.obj ⟨op S⟩),
      η.obj.of.obj.curve.marking 0 ≫ d.2.2.2 S η =
        ((d.1.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.marking i →
      let y := (d.2.2.1.app ⟨op S⟩).toFunctor.obj (ULiftHom.objUp.{1,0} η)
      Nonempty (((universalSections Y n β i).app ⟨op S⟩).toFunctor.obj y.fst ⟶ y) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro Mn1 d S η h y
  have spec : (actualStabilizationStableRange Y n β hStable).1 d :=
    (actualStabilizationStableRange Y n β hStable).2.property
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨_, θe, _, _, _, _, _, sectionEq, _⟩ := spec
  let l := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θe ⟨op S⟩)).app
    (ULiftHom.objUp.{1,0} η)
  let a := l.hom.down.hom.iso.hom.hom.curve
  let b := l.inv.down.hom.iso.hom.hom.curve
  have hab : a.hom ≫ b.hom = 𝟙 _ := by
    have he := congrArg ULift.down l.hom_inv_id
    exact congrArg (fun z => z.hom.iso.hom.hom.curve.hom) he
  let sec := yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
  have hs : sec ≫ a.hom = ((d.1.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.marking i := by
    simp only [a, l, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    exact (sectionEq S η).trans h
  have hm : sec = y.fst.obj.of.obj.curve.marking i := by
    calc
      sec = sec ≫ a.hom ≫ b.hom := by rw [hab]; exact (Category.comp_id sec).symm
      _ = _ := by rw [← Category.assoc, hs]; exact b.marking_comp_hom i
  let x := ((universalSections Y n β i).app ⟨op S⟩).toFunctor.obj y.fst
  have hx : x.fst = y.fst :=
    congrArg (fun u => (u.app ⟨op S⟩).toFunctor.obj y.fst) (universalSections_comp_proj Y n β i)
  obtain ⟨ψ,-⟩ := (tautologicalCurve_section_spec Y n β).2.2.2.2 S x y (eqToHom hx)
    ((congrArg (fun z => z ≫ (eqToHom hx).down.hom.iso.hom.hom.curve.hom)
      (universalSections_extraSection_eq_marking Y n β i S y.fst)).trans
      (((eqToHom hx).down.hom.iso.hom.hom.curve.marking_comp_hom i).trans hm.symm))
  exact ⟨ψ⟩

set_option backward.isDefEq.respectTransparency false in
/-- A test family is on the marked bubble section precisely when its contracted
extra point and the old marking agree as morphisms over the entire test scheme. -/
theorem forgettingCartier_collision_iff
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection Y n β hStable i) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let Mn1 := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : Mn1.obj ⟨op (Over.mk g)⟩),
      (s.hom.left.app ⟨op T⟩).toFunctor.essImage ((inclFibre (F := Mn1) T g).obj η) ↔
        η.obj.of.obj.curve.marking 0 ≫ d.2.2.2 (Over.mk g) η =
          ((d.1.app ⟨op (Over.mk g)⟩).toFunctor.obj η).obj.of.obj.curve.marking i := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro Mn1 d T g η
  obtain ⟨σ,⟨e⟩,hc⟩ := s.isLift
  let S := Over.mk g
  let x := (inclFibre (F := Mn1) T g).obj η
  have h := slicePresentation_essImage (degreeForgetfulMorphism_realization Y n β)
    (degreeForgetfulMorphism_realization Y (n+1) β) σ s.hom.left
    (Pseudofunctor.StrongTrans.id (sliceExtension Mn1))
    (Pseudofunctor.StrongTrans.id (sliceExtension Mn1)) HEq.rfl hc T g η x x (Iso.refl x) (Iso.refl x)
  refine h.trans ?_
  let E := (d.2.2.1.app ⟨op S⟩).toFunctor
  let c := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op S⟩)
  constructor
  · rintro ⟨ξ,⟨v⟩⟩
    let φ := (c.app (ULiftHom.objUp.{1,0} ξ)).inv ≫ E.map (ULift.up v.hom)
    exact (stabilization_at_marked_section Y n β hStable i S ξ η φ).choose_spec.2.1
  · intro hm
    obtain ⟨ψ⟩ := forgettingCartier_extra_at_mark Y n β hStable i S η hm
    let ξ := (E.obj (ULiftHom.objUp.{1,0} η)).fst
    have : E.IsEquivalence := actualStabilizationStableRange_eFirst_isEquivalence Y n β hStable S
    let m : (σ.app ⟨op S⟩).toFunctor.obj ξ ⟶ η := (E.preimage ((c.app ξ).hom ≫ ψ)).down
    have : IsGroupoid (Mn1.obj ⟨op S⟩) :=
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n+1) β (op S)
    have : IsIso m := IsGroupoid.all_isIso m
    exact ⟨ξ,⟨asIso m⟩⟩

end HodgeAtoms.Stack
