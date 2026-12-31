module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.sliceFibreCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pull
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pull_map_inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoricalPullback

namespace HodgeAtoms.Stack

private noncomputable abbrev Mn (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
  letI := degreeStableMapProperty_isClosed Y n β
  (degreeStableMapProperty Y n β).fullsubcategory

private noncomputable abbrev Mn1 (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
  Mn Y (n + 1) β

private noncomputable abbrev qSliceOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) : Mn1 Y n β ⟶ Mn Y n β :=
  (actualStabilizationStableRange Y n β hStable).2.val.1

private noncomputable def qOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    StackOver.Hom (stableMapDMRealization Y (n + 1) β)
      (stableMapDMRealization Y n β) :=
  (actualStabilizationStableRange Y n β hStable).2.val.2.1

private noncomputable abbrev eFirstOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    (Mn1 Y n β).comp catULift.{1} ⟶ (tautologicalCurve Y n β).1 :=
  (actualStabilizationStableRange Y n β hStable).2.val.2.2.1

private noncomputable def thetaEChoice (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  let d := (actualStabilizationStableRange Y n β hStable).2.val
  exact Classical.choose
    (actualStabilizationStableRange_theta_and_coherent Y n β hStable
      d.1 d.2.1 d.2.2.1 rfl rfl rfl)

private theorem qCohChoice (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    IsCoherentSliceComparison (degreeForgetfulMorphism_realization Y (n+1) β)
      (degreeForgetfulMorphism_realization Y n β)
      (qSliceOf Y n β hStable) (qOf Y n β hStable).left := by
  exact Classical.choose_spec
    (actualStabilizationStableRange_theta_and_coherent Y n β hStable
      (qSliceOf Y n β hStable) (qOf Y n β hStable) (eFirstOf Y n β hStable) rfl rfl rfl)

private noncomputable abbrev atlasPoint (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    (sliceExtension (Mn Y n β)).obj ⟨op b.U⟩ :=
  (b.map.app ⟨op b.U⟩).toFunctor.obj ⟨⟨𝟙 b.U⟩⟩

private noncomputable abbrev gQOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    b.U ⟶ Spec (.of ℂ) :=
  SliceExtension.g (atlasPoint Y n β b)

private noncomputable abbrev ξQOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    (Mn Y n β).obj ⟨op (Over.mk (gQOf Y n β b))⟩ :=
  (SliceExtension.base_eq (atlasPoint Y n β b)).symm ▸ (atlasPoint Y n β b).1.fiber

private noncomputable abbrev POf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    TauCeti.AlgebraicGeometry.PointedPrestableFamily b.U n :=
  (ξQOf Y n β b).obj.of.obj.curve

private noncomputable def secChoice (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) := by
  letI := degreeStableMapProperty_isClosed Y n β
  exact Classical.choose (exists_tautologicalCurve_section (Y := Y) (n := n) (β := β))

private theorem secChoice_base (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : Over (Spec (.of ℂ)))
    (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) :
    secChoice Y n β T x ≫ x.fst.obj.of.obj.curve.toBase = 𝟙 T.left := by
  let := degreeStableMapProperty_isClosed Y n β
  exact (Classical.choose_spec
    (exists_tautologicalCurve_section (Y := Y) (n := n) (β := β))).1 T x

private theorem secChoice_hom (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : Over (Spec (.of ℂ)))
    (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ : x ⟶ y) :
    secChoice Y n β T x ≫ φ.fst.down.hom.iso.hom.hom.curve.hom = secChoice Y n β T y := by
  let := degreeStableMapProperty_isClosed Y n β
  exact (Classical.choose_spec
    (exists_tautologicalCurve_section (Y := Y) (n := n) (β := β))).2.1 T x y φ

private theorem secChoice_map (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {T T' : Over (Spec (.of ℂ))} (f : T' ⟶ T)
    (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) :
    secChoice Y n β T' (((tautologicalCurve Y n β).1.map f.op.toLoc).toFunctor.obj x) ≫
      Limits.pullback.fst x.fst.obj.of.obj.curve.toBase f.left =
        f.left ≫ secChoice Y n β T x := by
  let := degreeStableMapProperty_isClosed Y n β
  exact (Classical.choose_spec
    (exists_tautologicalCurve_section (Y := Y) (n := n) (β := β))).2.2.1 f x

private theorem secChoice_full (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : Over (Spec (.of ℂ)))
    (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ : x.fst ⟶ y.fst)
    (h : secChoice Y n β T x ≫ φ.down.hom.iso.hom.hom.curve.hom = secChoice Y n β T y) :
    ∃ ψ : x ⟶ y, ψ.fst = φ := by
  let := degreeStableMapProperty_isClosed Y n β
  exact (Classical.choose_spec
    (exists_tautologicalCurve_section (Y := Y) (n := n) (β := β))).2.2.2.2.1 T x y φ h

private theorem secChoice_essSurj (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : Over (Spec (.of ℂ)))
    (ξ : (Mn Y n β).comp catULift.{1} |>.obj ⟨op T⟩)
    (z : T.left ⟶ ξ.obj.of.obj.curve.total)
    (hz : z ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left) :
    ∃ (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (e : x.fst ≅ ξ),
      secChoice Y n β T x ≫ e.hom.down.hom.iso.hom.hom.curve.hom = z := by
  let := degreeStableMapProperty_isClosed Y n β
  exact (Classical.choose_spec
    (exists_tautologicalCurve_section (Y := Y) (n := n) (β := β))).2.2.2.2.2.1 T ξ z hz

private theorem secChoice_mark (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (T : Over (Spec (.of ℂ)))
    (ξ : (Mn Y n β).comp catULift.{1} |>.obj ⟨op T⟩) :
    secChoice Y n β T (((universalSections Y n β i).app ⟨op T⟩).toFunctor.obj ξ) =
      (((universalSections Y n β i).app ⟨op T⟩).toFunctor.obj ξ).fst.obj.of.obj.curve.marking
        i := by
  let := degreeStableMapProperty_isClosed Y n β
  exact (Classical.choose_spec
    (exists_tautologicalCurve_section (Y := Y) (n := n) (β := β))).2.2.2.2.2.2 i T ξ

private theorem incl_pull_eq {C : Type*} [Category C] {S : C}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    {Q R : C} (f : R ⟶ Q) (g : Q ⟶ S) (l : R ⟶ S) (h : f ≫ g = l)
    (x : F.obj ⟨op (Over.mk g)⟩) :
    (inclFibre (F := F) R l).obj
      ((F.map (Over.homMk f h : Over.mk l ⟶ Over.mk g).op.toLoc).toFunctor.obj x) =
    ((sliceExtension F).map f.op.toLoc).toFunctor.obj ((inclFibre (F := F) Q g).obj x) :=
  pullObj_mk (F := F) (Over.homMk f h : Over.mk l ⟶ Over.mk g) x

private noncomputable def chartIso {C : Type 1} [Category.{0} C] {Q R S : C}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (a : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Q)) ⟶ sliceExtension F)
    (g : Q ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩)
    (e : (a.app ⟨op Q⟩).toFunctor.obj ⟨⟨𝟙 Q⟩⟩ ≅ (inclFibre (F := F) Q g).obj x)
    (f : R ⟶ Q) (l : R ⟶ S) (h : f ≫ g = l) :
    (a.app ⟨op R⟩).toFunctor.obj ⟨⟨f⟩⟩ ≅ (inclFibre (F := F) R l).obj
      ((F.map (Over.homMk f h : Over.mk l ⟶ Over.mk g).op.toLoc).toFunctor.obj x) :=
  (a.app ⟨op R⟩).toFunctor.mapIso (eqToIso (congrArg
    (fun k => (⟨⟨k⟩⟩ : ULift.{1} (Discrete (R ⟶ Q)))) (Category.comp_id f).symm)) ≪≫
    (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).app ⟨⟨𝟙 Q⟩⟩ ≪≫
    ((sliceExtension F).map f.op.toLoc).toFunctor.mapIso e ≪≫
    eqToIso (incl_pull_eq F f g l h x).symm

/-- The comparison between the atlas point at a test scheme and the pulled-back fibre object. -/
private noncomputable def bChartIso (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    {R : Scheme.{0}} (f : R ⟶ b.U) (g : R ⟶ Spec (.of ℂ))
    (hg : f ≫ gQOf Y n β b = g) :
    (b.map.app ⟨op R⟩).toFunctor.obj ⟨⟨f⟩⟩ ≅
      (inclFibre (F := Mn Y n β) R g).obj
        (((Mn Y n β).map
          ((Over.homMk f hg : Over.mk g ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
          (ξQOf Y n β b)) := by
  exact chartIso (Mn Y n β) b.map (gQOf Y n β b) (ξQOf Y n β b)
    (eqToIso (SliceExtension.mk_eta (atlasPoint Y n β b)).symm) f g hg

set_option backward.isDefEq.respectTransparency false in
/-- The section of the curve `P` produced by a slice object `η` and an isomorphism of its
forgotten curve with the pulled-back curve of `P`. -/
private noncomputable def psiFromSlice (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    {R : Scheme.{0}} (f : R ⟶ b.U) (g : R ⟶ Spec (.of ℂ))
    (hg : f ≫ gQOf Y n β b = g)
    (η : (Mn1 Y n β).obj ⟨op (Over.mk g)⟩)
    (φ_slice : ((qSliceOf Y n β hStable).app ⟨op (Over.mk g)⟩).toFunctor.obj η ≅
      ((Mn Y n β).map
        ((Over.homMk f hg : Over.mk g ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b)) :
    R ⟶ (POf Y n β b).total := by
  let T : Over (Spec (.of ℂ)) := Over.mk g
  let t := ((eFirstOf Y n β hStable).app ⟨op T⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} η)
  let α_t : t.fst ≅ ULiftHom.objUp.{1, 0}
      (((Mn Y n β).map
        ((Over.homMk f hg : Over.mk g ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b)) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (thetaEChoice Y n β hStable) ⟨op T⟩)).app (ULiftHom.objUp.{1, 0} η) ≪≫
        ULiftHom.up.mapIso φ_slice
  exact secChoice Y n β T t ≫ α_t.hom.down.hom.iso.hom.hom.curve.hom ≫
    Limits.pullback.fst (POf Y n β b).toBase f

set_option backward.isDefEq.respectTransparency false in
private theorem psiFromSlice_comp_toBase (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    {R : Scheme.{0}} (f : R ⟶ b.U) (g : R ⟶ Spec (.of ℂ))
    (hg : f ≫ gQOf Y n β b = g)
    (η : (Mn1 Y n β).obj ⟨op (Over.mk g)⟩)
    (φ_slice : ((qSliceOf Y n β hStable).app ⟨op (Over.mk g)⟩).toFunctor.obj η ≅
      ((Mn Y n β).map
        ((Over.homMk f hg : Over.mk g ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b)) :
    psiFromSlice Y n β hStable b f g hg η φ_slice ≫ (POf Y n β b).toBase = f := by
  unfold psiFromSlice
  dsimp only
  rw [Category.assoc, Category.assoc, Limits.pullback.condition]
  let T : Over (Spec (.of ℂ)) := Over.mk g
  let t := ((eFirstOf Y n β hStable).app ⟨op T⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} η)
  let ξf := ((Mn Y n β).map
      ((Over.homMk f hg : Over.mk g ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b)
  let α_t : t.fst ≅ ULiftHom.objUp.{1, 0} ξf :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (thetaEChoice Y n β hStable) ⟨op T⟩)).app (ULiftHom.objUp.{1, 0} η) ≪≫
        ULiftHom.up.mapIso φ_slice
  change (secChoice Y n β T t ≫ α_t.hom.down.hom.iso.hom.hom.curve.hom ≫
    Limits.pullback.snd (POf Y n β b).toBase f) ≫ f = f
  have hξ : (ξf.obj.of.obj).curve = (POf Y n β b).pullback f := rfl
  have hα := PointedPrestableFamily.Hom.hom_comp_toBase (α_t.hom.down.hom.iso.hom.hom.curve)
  have hsec : secChoice Y n β T t ≫ (t.fst.obj.of.obj).curve.toBase = 𝟙 R :=
    secChoice_base Y n β T t
  have hα' : (α_t.hom.down.hom.iso.hom.hom.curve).hom ≫
        Limits.pullback.snd (POf Y n β b).toBase f = (t.fst.obj.of.obj).curve.toBase :=
    hα
  rw [hα', hsec]
  exact Category.id_comp f

set_option backward.isDefEq.respectTransparency false in
private noncomputable def moveTrans {C : Type 1} [Category.{0} C]
    {A B D E : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0,1}}
    (h₁ : A = D) (h₂ : B = E) (Q : A ⟶ B) : D ⟶ E := h₁ ▸ h₂ ▸ Q

private theorem qCohSpec {C : Type 1} [Category.{0} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {A B : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0,1}}
    (h₁ : A = sliceExtension F) (h₂ : B = sliceExtension G)
    (q : F ⟶ G) (Q : A ⟶ B) (h : IsCoherentSliceComparison h₁ h₂ q Q) :
    IsCoherentSliceComparison rfl rfl q (moveTrans h₁ h₂ Q) := by
  subst A B
  exact h

private theorem moveTrans_refl {C : Type 1} [Category.{0} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {A B : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0,1}}
    (h₁ : A = sliceExtension F) (h₂ : B = sliceExtension G)
    (q : F ⟶ G) (Q : A ⟶ B) (h : IsCoherentSliceComparison h₁ h₂ q Q)
    (Q' : sliceExtension F ⟶ sliceExtension G) (he : moveTrans h₁ h₂ Q = Q') :
    IsCoherentSliceComparison rfl rfl q Q' := by
  subst Q'
  exact qCohSpec h₁ h₂ q Q h

private noncomputable abbrev qTransport (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n) : sliceExtension (Mn1 Y n β) ⟶ sliceExtension (Mn Y n β) :=
  (qOf Y n β h).left

private theorem qComparison (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n) :
    IsCoherentSliceComparison rfl rfl (qSliceOf Y n β h) (qTransport Y n β h) :=
  moveTrans_refl (F := Mn1 Y n β) (G := Mn Y n β)
    (degreeForgetfulMorphism_realization Y (n+1) β) (degreeForgetfulMorphism_realization Y n β)
    (qSliceOf Y n β h) (qOf Y n β h).left (qCohChoice Y n β h) (qTransport Y n β h) rfl

private noncomputable def fibreChoice {C : Type 1} [Category.{0} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (h : IsCoherentSliceComparison rfl rfl q Q) := by
  unfold IsCoherentSliceComparison at h
  dsimp only at h
  exact Classical.choose h

private noncomputable def qCohFun (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) := by
  exact fibreChoice (qSliceOf Y n β hStable) (qTransport Y n β hStable) (qComparison Y n β hStable)

private theorem curve_hom_comp (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {T : Over (Spec (.of ℂ))}
    {X Y' Z : (Mn Y n β).obj ⟨op T⟩} (f : X ⟶ Y') (g : Y' ⟶ Z) :
    (f ≫ g).hom.iso.hom.hom.curve.hom =
      f.hom.iso.hom.hom.curve.hom ≫ g.hom.iso.hom.hom.curve.hom := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem psiFromSlice_eq_of_hom (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    {R : Scheme.{0}} {f : R ⟶ b.U} {g : R ⟶ Spec (.of ℂ)}
    (hg : f ≫ gQOf Y n β b = g)
    {η₁ η₂ : (Mn1 Y n β).obj ⟨op (Over.mk g)⟩} (μ : η₁ ⟶ η₂)
    {φ₁ : ((qSliceOf Y n β hStable).app ⟨op (Over.mk g)⟩).toFunctor.obj η₁ ≅
      ((Mn Y n β).map
        ((Over.homMk f hg : Over.mk g ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b)}
    {φ₂ : ((qSliceOf Y n β hStable).app ⟨op (Over.mk g)⟩).toFunctor.obj η₂ ≅
      ((Mn Y n β).map
        ((Over.homMk f hg : Over.mk g ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b)}
    (hφ : φ₁.hom =
      ((qSliceOf Y n β hStable).app ⟨op (Over.mk g)⟩).toFunctor.map μ ≫ φ₂.hom) :
    psiFromSlice Y n β hStable b f g hg η₁ φ₁ =
      psiFromSlice Y n β hStable b f g hg η₂ φ₂ := by
  let T : Over (Spec (.of ℂ)) := Over.mk g
  let ξf := ((Mn Y n β).map
      ((Over.homMk f hg : Over.mk g ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
      (ξQOf Y n β b)
  let t₁ := ((eFirstOf Y n β hStable).app ⟨op T⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} η₁)
  let t₂ := ((eFirstOf Y n β hStable).app ⟨op T⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} η₂)
  let θT := Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp (thetaEChoice Y n β hStable) ⟨op T⟩)
  let θ₁ := θT.app (ULiftHom.objUp.{1, 0} η₁)
  let θ₂ := θT.app (ULiftHom.objUp.{1, 0} η₂)
  let α₁ : t₁.fst ≅ ULiftHom.objUp.{1, 0} ξf := θ₁ ≪≫ ULiftHom.up.mapIso φ₁
  let α₂ : t₂.fst ≅ ULiftHom.objUp.{1, 0} ξf := θ₂ ≪≫ ULiftHom.up.mapIso φ₂
  let τ : t₁ ⟶ t₂ := ((eFirstOf Y n β hStable).app ⟨op T⟩).toFunctor.map (ULift.up μ)
  have hα : τ.fst ≫ α₂.hom = α₁.hom := by
    have hnat' : τ.fst ≫ θ₂.hom =
        θ₁.hom ≫ ULiftHom.up.map
          (((qSliceOf Y n β hStable).app ⟨op T⟩).toFunctor.map μ) := by
      have h := θT.hom.naturality (ULift.up μ)
      have hright :
          (((liftStrongTrans.{1} (qSliceOf Y n β hStable)).app ⟨op T⟩).toFunctor).map
            (ULift.up μ) =
            ULiftHom.up.map
              (((qSliceOf Y n β hStable).app ⟨op T⟩).toFunctor.map μ) := by
        change (((catULift.{1}.map
            ((qSliceOf Y n β hStable).app ⟨op T⟩)).toFunctor).map (ULift.up μ)) =
          ULiftHom.up.map (((qSliceOf Y n β hStable).app ⟨op T⟩).toFunctor.map μ)
        exact catULift_map_map (F := (qSliceOf Y n β hStable).app ⟨op T⟩)
          (f := ULift.up μ)
      have h' := h.trans (congrArg
        (fun k => θT.hom.app (ULiftHom.objUp.{1, 0} η₁) ≫ k) hright)
      exact h'
    calc
      τ.fst ≫ α₂.hom
          = τ.fst ≫ (θ₂.hom ≫ ULiftHom.up.map φ₂.hom) := rfl
      _ = (τ.fst ≫ θ₂.hom) ≫ ULiftHom.up.map φ₂.hom := by rw [Category.assoc]
      _ = (θ₁.hom ≫ ULiftHom.up.map
            (((qSliceOf Y n β hStable).app ⟨op T⟩).toFunctor.map μ)) ≫
          ULiftHom.up.map φ₂.hom := by rw [hnat']
      _ = θ₁.hom ≫ ULiftHom.up.map
            ((((qSliceOf Y n β hStable).app ⟨op T⟩).toFunctor.map μ) ≫ φ₂.hom) := by
            rw [Category.assoc, ← Functor.map_comp]
      _ = θ₁.hom ≫ ULiftHom.up.map φ₁.hom := by rw [← hφ]
      _ = α₁.hom := rfl
  have hcurve : α₁.hom.down.hom.iso.hom.hom.curve.hom =
      (τ.fst.down).hom.iso.hom.hom.curve.hom ≫
        α₂.hom.down.hom.iso.hom.hom.curve.hom := by
    rw [hα.symm]
    have hdown : (τ.fst ≫ α₂.hom).down = τ.fst.down ≫ α₂.hom.down := rfl
    rw [hdown]
    exact curve_hom_comp Y n β τ.fst.down α₂.hom.down
  unfold psiFromSlice
  dsimp only
  change (secChoice Y n β T t₁ ≫ α₁.hom.down.hom.iso.hom.hom.curve.hom ≫
      Limits.pullback.fst (POf Y n β b).toBase f) =
    (secChoice Y n β T t₂ ≫ α₂.hom.down.hom.iso.hom.hom.curve.hom ≫
      Limits.pullback.fst (POf Y n β b).toBase f)
  rw [hcurve]
  have hsec := secChoice_hom Y n β T t₁ t₂ τ
  calc
    (secChoice Y n β T t₁ ≫
        ((τ.fst.down).hom.iso.hom.hom.curve.hom ≫
          α₂.hom.down.hom.iso.hom.hom.curve.hom)) ≫
        Limits.pullback.fst (POf Y n β b).toBase f
        = ((secChoice Y n β T t₁ ≫ (τ.fst.down).hom.iso.hom.hom.curve.hom) ≫
          α₂.hom.down.hom.iso.hom.hom.curve.hom) ≫
          Limits.pullback.fst (POf Y n β b).toBase f := by
            simp only [Category.assoc]
    _ = (secChoice Y n β T t₂ ≫ α₂.hom.down.hom.iso.hom.hom.curve.hom) ≫
          Limits.pullback.fst (POf Y n β b).toBase f := by
            rw [hsec]

local notation "overArrow" f:max g:max => (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)

private noncomputable def chartPoint {S T R : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (h : IsCoherentSliceComparison rfl rfl q Q)
    (b : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension G)
    (g : T ⟶ S) (x : G.obj ⟨op (Over.mk g)⟩)
    (e : (b.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ ≅ (inclFibre (F := G) T g).obj x)
    (f : R ⟶ T) (l : R ⟶ S) (hl : f ≫ g = l)
    (y : F.obj ⟨op (Over.mk l)⟩)
    (a : (q.app ⟨op (Over.mk l)⟩).toFunctor.obj y ≅
      (G.map (Over.homMk f hl : Over.mk l ⟶ Over.mk g).op.toLoc).toFunctor.obj x) :
    CategoricalPullback (Q.app ⟨op R⟩).toFunctor (b.app ⟨op R⟩).toFunctor :=
  ⟨(inclFibre (F := F) R l).obj y, ⟨⟨f⟩⟩,
    (fibreChoice q Q h R l).app y ≪≫ (inclFibre (F := G) R l).mapIso a ≪≫
      (chartIso G b g x e f l hl).symm⟩

private noncomputable def slicePoint (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    {R : Scheme.{0}}
    (f : R ⟶ b.U) (g : R ⟶ Spec (.of ℂ)) (hg : f ≫ (gQOf Y n β b) = g)
    (η : (Mn1 Y n β).obj ⟨op (Over.mk g)⟩) (φ : (((qSliceOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).obj η ≅
        (((Mn Y n β).map ((Over.homMk f hg : (Over.mk g) ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b))) :
    CategoricalPullback (((qOf Y n β h).left).app ⟨op R⟩).toFunctor (b.map.app ⟨op R⟩).toFunctor :=
  ⟨(inclFibre (F := Mn1 Y n β) R g).obj η, ⟨⟨f⟩⟩,
    (qCohFun Y n β h R g).app η ≪≫ (inclFibre (F := Mn Y n β) R g).mapIso φ ≪≫ (bChartIso Y n β b f g hg).symm⟩

private noncomputable abbrev bTransport (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    (schemeStack b.U).toSchPseudofunctor ⟶ sliceExtension (Mn Y n β) :=
  b.map

private noncomputable def bEta (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    ((bTransport Y n β b).app ⟨op b.U⟩).toFunctor.obj ⟨⟨𝟙 b.U⟩⟩ ≅
      (inclFibre (F := Mn Y n β) b.U (gQOf Y n β b)).obj (ξQOf Y n β b) :=
  eqToIso (SliceExtension.mk_eta (atlasPoint Y n β b)).symm

private noncomputable abbrev chartRep (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (h : β ≠ 0 ∨ 3 ≤ n) (W : SpaceRep (qOf Y n β h).left b.map) :
    SpaceRep (qTransport Y n β h) (bTransport Y n β b) := W

private theorem slicePoint_chart (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (W : SpaceRep (qOf Y n β h).left b.map)
    {R : Scheme.{0}}
    (f : R ⟶ b.U) (g : R ⟶ Spec (.of ℂ)) (hg : f ≫ (gQOf Y n β b) = g)
    (η : (Mn1 Y n β).obj ⟨op (Over.mk g)⟩) (φ : (((qSliceOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).obj η ≅
        (((Mn Y n β).map ((Over.homMk f hg : (Over.mk g) ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b))) :
    W.pointOf (slicePoint Y n β h b f g hg η φ) =
      (chartRep Y n β b h W).pointOf (b := op R)
        (chartPoint (S := Spec (.of ℂ)) (T := b.U) (R := R) (F := Mn1 Y n β) (G := Mn Y n β)
          (qSliceOf Y n β h) (qTransport Y n β h) (qComparison Y n β h) (bTransport Y n β b)
          (gQOf Y n β b) (ξQOf Y n β b) (bEta Y n β b) f g hg η φ) := by
  unfold slicePoint chartPoint qCohFun bChartIso bEta
  rfl

private theorem compareIso {C D : Type*} [Category C] [Category D] (V : C ⥤ D)
    [V.Full] [V.Faithful] {x y : C} {a b : D} (d : a ≅ V.obj x) (j : b ≅ V.obj y)
    (e : a ≅ b) :
    d ≪≫ V.mapIso (V.preimageIso (d.symm ≪≫ e ≪≫ j)) ≪≫ j.symm = e := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem presentPoint (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (W : SpaceRep (qOf Y n β h).left b.map)
    {R : Scheme.{0}}
    (x : W.space.obj (op R)) :
    ∃ (f' : R ⟶ b.U) (y : (Mn1 Y n β).obj ⟨op (Over.mk (f' ≫ (gQOf Y n β b)))⟩)
      (a : ((qSliceOf Y n β h).app ⟨op (Over.mk (f' ≫ (gQOf Y n β b)))⟩).toFunctor.obj y ≅
        ((Mn Y n β).map (Over.homMk f' rfl : Over.mk (f' ≫ (gQOf Y n β b)) ⟶ Over.mk
            (gQOf Y n β b)).op.toLoc).toFunctor.obj (ξQOf Y n β b)),
      W.pointOf (slicePoint Y n β h b f' _ rfl y a) = x := by
  rw [← W.pointOf_objOf x]
  generalize W.objOf x = z
  rcases z with ⟨v, ⟨⟨k⟩⟩, e⟩
  obtain ⟨l, y, rfl⟩ : ∃ l y, v = SliceExtension.mk (F := Mn1 Y n β) l y :=
    ⟨_, _, (SliceExtension.mk_eta v).symm⟩
  have hl := eq_of_inclFibre_iso (F := Mn Y n β)
    (((qCohFun Y n β h R l).app y).symm ≪≫ e ≪≫ bChartIso Y n β b k _ rfl)
  subst l
  let a := (inclFibre (F := Mn Y n β) R (k ≫ (gQOf Y n β b))).preimageIso
    (((qCohFun Y n β h R (k ≫ (gQOf Y n β b))).app y).symm ≪≫ e ≪≫ bChartIso Y n β b k _ rfl)
  refine ⟨k, y, a, congrArg (fun j => W.pointOf (b := op R)
    ⟨(inclFibre (F := Mn1 Y n β) R (k ≫ gQOf Y n β b)).obj y, ⟨⟨k⟩⟩, j⟩) ?_⟩
  exact compareIso (inclFibre (F := Mn Y n β) R (k ≫ gQOf Y n β b))
    ((qCohFun Y n β h R (k ≫ gQOf Y n β b)).app y) (bChartIso Y n β b k _ rfl) e

set_option backward.isDefEq.respectTransparency false in
private theorem point_eq_iff (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (W : SpaceRep (qOf Y n β h).left b.map)
    {R : Scheme.{0}}
    (f : R ⟶ b.U) (g : R ⟶ Spec (.of ℂ)) (hg : f ≫ (gQOf Y n β b) = g)
    (η : (Mn1 Y n β).obj ⟨op (Over.mk g)⟩) (φ : (((qSliceOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).obj η ≅
        (((Mn Y n β).map ((Over.homMk f hg : (Over.mk g) ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b)))
    {y : (Mn1 Y n β).obj ⟨op (Over.mk g)⟩} (a : (((qSliceOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).obj y ≅
        (((Mn Y n β).map ((Over.homMk f hg : (Over.mk g) ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b))) :
    W.pointOf (slicePoint Y n β h b f g hg η φ) = W.pointOf (slicePoint Y n β h b f g hg y a) ↔
      psiFromSlice Y n β h b f g hg η φ = psiFromSlice Y n β h b f g hg y a := by
  let U := inclFibre (F := Mn1 Y n β) R g
  let V := inclFibre (F := Mn Y n β) R g
  let Q := (((qOf Y n β h).left).app ⟨op R⟩).toFunctor
  have sq (m : η ⟶ y) :
      Q.map (U.map m) ≫ (slicePoint Y n β h b f g hg y a).iso.hom = (slicePoint Y n β h b f g hg η φ).iso.hom ↔
        φ.hom = (((qSliceOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).map m ≫ a.hom := by
    have hn : Q.map (U.map m) ≫ (qCohFun Y n β h R g).hom.app y =
        (qCohFun Y n β h R g).hom.app η ≫ V.map ((((qSliceOf Y n β h).app ⟨op
            (Over.mk g)⟩).toFunctor).map m) := (qCohFun Y n β h R g).hom.naturality m
    change Q.map (U.map m) ≫ (qCohFun Y n β h R g).hom.app y ≫ V.map a.hom ≫ (bChartIso Y n β b f g hg).inv =
      (qCohFun Y n β h R g).hom.app η ≫ V.map φ.hom ≫ (bChartIso Y n β b f g hg).inv ↔ _
    rw [← Category.assoc, hn, Category.assoc, cancel_epi, ← Category.assoc,
      cancel_mono, ← Functor.map_comp]
    exact ⟨fun e => (V.map_injective e).symm, fun e => congrArg V.map e.symm⟩
  rw [W.pointOf_eq_iff]
  constructor
  · rintro ⟨e⟩
    let m : η ⟶ y := U.preimage e.hom.fst
    apply psiFromSlice_eq_of_hom Y n β h b hg m
    apply (sq m).mp
    have hs : e.hom.snd = 𝟙 _ := Discrete.hom_eq
    rw [show U.map m = e.hom.fst from U.map_preimage _]
    exact e.hom.w.trans (by erw [hs, CategoryTheory.Functor.map_id, Category.comp_id])
  intro he
  let t := (((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).obj (ULiftHom.objUp.{1,0} η)
  let t' := (((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).obj (ULiftHom.objUp.{1,0} y)
  let θT := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (thetaEChoice Y n β h) ⟨op (Over.mk g)⟩)
  let α : t.fst ≅ ULiftHom.objUp.{1,0} ((((Mn Y n β).map ((Over.homMk f hg : (Over.mk g) ⟶ Over.mk
      (gQOf Y n β b))).op.toLoc).toFunctor.obj (ξQOf Y n β b))) :=
    θT.app (ULiftHom.objUp.{1,0} η) ≪≫ ULiftHom.up.mapIso φ
  let δ : t'.fst ≅ ULiftHom.objUp.{1,0} ((((Mn Y n β).map ((Over.homMk f hg : (Over.mk g) ⟶ Over.mk
      (gQOf Y n β b))).op.toLoc).toFunctor.obj (ξQOf Y n β b))) :=
    θT.app (ULiftHom.objUp.{1,0} y) ≪≫ ULiftHom.up.mapIso a
  have hsec : secChoice Y n β (Over.mk g) t ≫ α.hom.down.hom.iso.hom.hom.curve.hom =
      secChoice Y n β (Over.mk g) t' ≫ δ.hom.down.hom.iso.hom.hom.curve.hom := by
    apply pullback.hom_ext (f := (POf Y n β b).toBase) (g := f)
    · rw [Category.assoc, Category.assoc]
      exact he
    · change _ ≫ (((Mn Y n β).map ((Over.homMk f hg : (Over.mk g) ⟶ Over.mk
        (gQOf Y n β b))).op.toLoc).toFunctor.obj (ξQOf Y n β b)).obj.of.obj.curve.toBase = _ ≫
        (((Mn Y n β).map ((Over.homMk f hg : (Over.mk g) ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj
        (ξQOf Y n β b)).obj.of.obj.curve.toBase
      rw [Category.assoc, Category.assoc]
      erw [
        PointedPrestableFamily.Hom.hom_comp_toBase α.hom.down.hom.iso.hom.hom.curve,
        PointedPrestableFamily.Hom.hom_comp_toBase δ.hom.down.hom.iso.hom.hom.curve,
        secChoice_base Y n β _ t, secChoice_base Y n β _ t']
  obtain ⟨τ, hτ⟩ := secChoice_full Y n β (Over.mk g) t t' (α.hom ≫ δ.inv) (by
    change secChoice Y n β (Over.mk g) t ≫ (α.hom.down ≫ δ.inv.down).hom.iso.hom.hom.curve.hom = _
    rw [curve_hom_comp Y n β, ← Category.assoc, hsec, Category.assoc,
      ← curve_hom_comp Y n β]
    have hi : δ.hom.down ≫ δ.inv.down = 𝟙 _ := congrArg ULift.down δ.hom_inv_id
    rw [hi]
    change _ ≫ 𝟙 _ = _
    exact Category.comp_id _)
  have : (((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).IsEquivalence
      := actualStabilizationStableRange_eFirst_isEquivalence Y n β h (Over.mk g)
  let m : η ⟶ y := ((((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).preimage τ).down
  have hm : (((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).map (ULift.up m) = τ :=
      (((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).map_preimage τ
  have hm' : φ.hom = (((qSliceOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).map m ≫ a.hom := by
    have hn : ((((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).map (ULift.up m)).fst ≫ (θT.app
        (ULiftHom.objUp.{1,0} y)).hom =
        (θT.app (ULiftHom.objUp.{1,0} η)).hom ≫ ULiftHom.up.map ((((qSliceOf Y n β h).app ⟨op
            (Over.mk g)⟩).toFunctor).map m) :=
      θT.hom.naturality (ULift.up m)
    have hh : ((((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).map (ULift.up m)).fst ≫ δ.hom = α.hom := by
      rw [hm, hτ, Category.assoc, δ.inv_hom_id, Category.comp_id]
    change _ ≫ (θT.app (ULiftHom.objUp.{1,0} y)).hom ≫ ULiftHom.up.map a.hom =
      (θT.app (ULiftHom.objUp.{1,0} η)).hom ≫ ULiftHom.up.map φ.hom at hh
    rw [← Category.assoc, hn, Category.assoc, cancel_epi, ← Functor.map_comp] at hh
    exact congrArg ULift.down hh.symm
  have : IsGroupoid ((Mn1 Y n β).obj ⟨op (Over.mk g)⟩) :=
    HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n+1) β (op (Over.mk g))
  have : IsIso m := IsGroupoid.all_isIso m
  refine ⟨CategoricalPullback.mkIso (U.mapIso (asIso m)) (Iso.refl _) ?_⟩
  erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
  exact (sq m).mpr hm'

set_option backward.isDefEq.respectTransparency false in
private theorem point_surj (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    {R : Scheme.{0}}
    (f : R ⟶ b.U) (g : R ⟶ Spec (.of ℂ)) (hg : f ≫ (gQOf Y n β b) = g)
    (c : R ⟶ (POf Y n β b).total) (hc : c ≫ (POf Y n β b).toBase = f) :
    ∃ (y : (Mn1 Y n β).obj ⟨op (Over.mk g)⟩) (a : (((qSliceOf Y n β h).app ⟨op
        (Over.mk g)⟩).toFunctor).obj y ≅ (((Mn Y n β).map ((Over.homMk f hg : (Over.mk g) ⟶ Over.mk
        (gQOf Y n β b))).op.toLoc).toFunctor.obj (ξQOf Y n β b))), psiFromSlice Y n β h b f g hg y a = c := by
  let z := pullback.lift c (𝟙 R) (show c ≫ (POf Y n β b).toBase = 𝟙 R ≫ f by rw [hc, Category.id_comp])
  obtain ⟨t, δ, ht⟩ := secChoice_essSurj Y n β (Over.mk g) (ULiftHom.objUp.{1,0} (((Mn Y n β).map
      ((Over.homMk f hg : (Over.mk g) ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj (ξQOf Y n β b))) z
    (pullback.lift_snd _ _ _)
  have : (((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).IsEquivalence
      := actualStabilizationStableRange_eFirst_isEquivalence Y n β h (Over.mk g)
  let y : (Mn1 Y n β).obj ⟨op (Over.mk g)⟩ := ULiftHom.objDown.{1,0} ((((eFirstOf Y n β h).app ⟨op
      (Over.mk g)⟩).toFunctor).objPreimage t)
  let e : (((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).obj (ULiftHom.objUp.{1,0} y) ≅ t :=
      (((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).objObjPreimageIso t
  let π := ((tautologicalCurve Y n β).2.app ⟨op (Over.mk g)⟩).toFunctor
  let d : ((((eFirstOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).obj (ULiftHom.objUp.{1,0} y)).fst
      ≅ ULiftHom.objUp.{1,0} ((((qSliceOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).obj y) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (thetaEChoice Y n β h) ⟨op (Over.mk g)⟩)).app
        (ULiftHom.objUp.{1,0} y)
  let a : (((qSliceOf Y n β h).app ⟨op (Over.mk g)⟩).toFunctor).obj y ≅ ((((Mn Y n β).map ((Over.homMk f hg :
      (Over.mk g) ⟶ Over.mk (gQOf Y n β b))).op.toLoc).toFunctor.obj (ξQOf Y n β b))) := ULiftHom.down.mapIso
      (d.symm ≪≫ π.mapIso e ≪≫ δ)
  refine ⟨y, a, ?_⟩
  have ha : (d.hom ≫ ULiftHom.up.map a.hom).down = e.hom.fst.down ≫ δ.hom.down := by
    change (d.hom ≫ d.inv ≫ π.map e.hom ≫ δ.hom).down = _
    rw [d.hom_inv_id_assoc]
    rfl
  change secChoice Y n β (Over.mk g) _ ≫ (d.hom ≫ ULiftHom.up.map a.hom).down.hom.iso.hom.hom.curve.hom ≫
    pullback.fst (POf Y n β b).toBase f = c
  rw [ha, curve_hom_comp Y n β, Category.assoc, ← Category.assoc, secChoice_hom,
    ← Category.assoc, ht]
  exact pullback.lift_fst _ _ _

-- Naturality at two successive arrows out of a representable.
set_option backward.isDefEq.respectTransparency false in
private theorem chart_comp {C : Type 1} [Category.{0} C] {R R' Q : C}
    {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0,1}}
    (a : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Q)) ⟶ H)
    (k : R ⟶ Q) (u : R' ⟶ R) (x : H.obj ⟨op Q⟩)
    (e : (a.app ⟨op Q⟩).toFunctor.obj ⟨⟨𝟙 Q⟩⟩ ⟶ x)
    (i : (show (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Q)).obj ⟨op R⟩ from ⟨⟨k⟩⟩) ⟶
      ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj Q)).map k.op.toLoc).toFunctor.obj ⟨⟨𝟙 Q⟩⟩)
    (j : (show (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Q)).obj ⟨op R'⟩ from ⟨⟨u ≫ k⟩⟩) ⟶
      ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj Q)).map (u ≫ k).op.toLoc).toFunctor.obj ⟨⟨𝟙 Q⟩⟩) :
    (a.naturality u.op.toLoc).inv.toNatTrans.app ⟨⟨k⟩⟩ ≫
      (a.app ⟨op R'⟩).toFunctor.map j ≫
      (a.naturality (k.op.toLoc ≫ u.op.toLoc)).hom.toNatTrans.app ⟨⟨𝟙 Q⟩⟩ ≫
      (H.map (k.op.toLoc ≫ u.op.toLoc)).toFunctor.map e =
    (H.map u.op.toLoc).toFunctor.map ((a.app ⟨op R⟩).toFunctor.map i ≫
      (a.naturality k.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 Q⟩⟩ ≫
      (H.map k.op.toLoc).toFunctor.map e) ≫
      (H.mapComp k.op.toLoc u.op.toLoc).inv.toNatTrans.app x := by
  let S := (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Q))
  have hj : j ≫ (S.mapComp k.op.toLoc u.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 Q⟩⟩ =
      (S.map u.op.toLoc).toFunctor.map i := Discrete.hom_eq
  have hn := (a.naturality u.op.toLoc).hom.toNatTrans.naturality i
  have hm := (H.mapComp k.op.toLoc u.op.toLoc).inv.toNatTrans.naturality e
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hn hm
  erw [Pseudofunctor.StrongTrans.naturality_comp_hom_app a k.op.toLoc u.op.toLoc ⟨⟨𝟙 Q⟩⟩]
  simp only [Category.assoc, Functor.map_comp]
  erw [← Category.assoc ((a.app ⟨op R'⟩).toFunctor.map j), ← Functor.map_comp, hj,
    ← Category.assoc ((a.app ⟨op R'⟩).toFunctor.map _), hn, Category.assoc]
  have hi := ((Cat.Hom.toNatIso (a.naturality u.op.toLoc)).app ⟨⟨k⟩⟩).inv_hom_id
  erw [← Category.assoc, hi, Category.id_comp, ← hm]

set_option backward.isDefEq.respectTransparency false in
private theorem pull_id_transport {C : Type*} [Category C] {S : C}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    {Q R : C} (f : R ⟶ Q) (g : Q ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩)
    {z : (sliceExtension F).obj ⟨op R⟩}
    (w : z ⟶ ((sliceExtension F).map f.op.toLoc).toFunctor.obj ((inclFibre (F := F) Q g).obj x)) :
    w ≫ eqToHom (incl_pull_eq F f g _ rfl x).symm = w := by
  exact Category.comp_id w

private theorem inv_transport {C : Type*} [Category C] {a b c : C}
    (d : a = b) (l : b ≅ c) (m : a ≅ c)
    (h : eqToHom d ≫ l.hom = m.hom ≫ eqToHom (rfl : c = c)) :
    l.inv ≫ eqToHom d.symm = m.inv := by
  rw [eqToHom_refl, Category.comp_id] at h
  have he : eqToIso d ≪≫ l = m := Iso.ext h
  exact congrArg Iso.inv he

set_option backward.isDefEq.respectTransparency false in
private theorem pullComp_inv_incl {C : Type*} [Category C] {S : C}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    {Q R R' : C} (f : R ⟶ Q) (u : R' ⟶ R) (g : Q ⟶ S)
    (x : F.obj ⟨op (Over.mk g)⟩) :
    let k := overArrow f g
    let v := overArrow u (f ≫ g)
    let i := inclFibre (F := F) R' (u ≫ f ≫ g)
    let H := sliceExtension F
    let z := (inclFibre (F := F) Q g).obj x
    (∀ (d : i.obj ((F.map (k.op.toLoc ≫ v.op.toLoc)).toFunctor.obj x) =
          (H.map (f.op.toLoc ≫ u.op.toLoc)).toFunctor.obj z)
       (c : i.obj ((F.map v.op.toLoc).toFunctor.obj ((F.map k.op.toLoc).toFunctor.obj x)) =
          (H.map u.op.toLoc).toFunctor.obj ((H.map f.op.toLoc).toFunctor.obj z)),
      eqToHom d ≫ (H.mapComp f.op.toLoc u.op.toLoc).hom.toNatTrans.app z =
        i.map ((F.mapComp k.op.toLoc v.op.toLoc).hom.toNatTrans.app x) ≫ eqToHom c) →
    (H.mapComp f.op.toLoc u.op.toLoc).inv.toNatTrans.app z ≫
        eqToHom (incl_pull_eq F (u ≫ f) g _ (Category.assoc u f g) x).symm =
      i.map ((F.mapComp k.op.toLoc v.op.toLoc).inv.toNatTrans.app x) := by
  intro k v i H z hc
  let d := incl_pull_eq F (u ≫ f) g _ (Category.assoc u f g) x
  let l := (Cat.Hom.toNatIso (H.mapComp f.op.toLoc u.op.toLoc)).app z
  let m := i.mapIso ((Cat.Hom.toNatIso (F.mapComp k.op.toLoc v.op.toLoc)).app x)
  exact inv_transport d l m (hc d rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem scheme_comp {Q R R' S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (f : R ⟶ Q) (u : R' ⟶ R) (g : Q ⟶ S)
    (x : F.obj ⟨op (Over.mk g)⟩)
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S)) :
    ((sliceExtension F).mapComp f.op.toLoc u.op.toLoc).inv.toNatTrans.app
        ((inclFibre (F := F) Q g).obj x) ≫
      eqToHom (incl_pull_eq F (u ≫ f) g _ (Category.assoc u f g) x).symm =
      (inclFibre (F := F) R' (u ≫ f ≫ g)).map
        ((F.mapComp (overArrow f g).op.toLoc (overArrow u (f ≫ g)).op.toLoc).inv.toNatTrans.app x) :=
  pullComp_inv_incl F f u g x (SmoothAmbientConeQuotient.pullComp_hom_app_mk F hG hS f u g x)

set_option backward.isDefEq.respectTransparency false in
private theorem chart_transport {C : Type 1} [Category.{0} C] {Q R R' S : C}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (a : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Q)) ⟶ sliceExtension F)
    (f : R ⟶ Q) (u : R' ⟶ R) (g : Q ⟶ S)
    (x : F.obj ⟨op (Over.mk g)⟩)
    (e : (a.app ⟨op Q⟩).toFunctor.obj ⟨⟨𝟙 Q⟩⟩ ≅ (inclFibre (F := F) Q g).obj x)
    (hi : ((sliceExtension F).mapComp f.op.toLoc u.op.toLoc).inv.toNatTrans.app
        ((inclFibre (F := F) Q g).obj x) ≫
      eqToHom (incl_pull_eq F (u ≫ f) g _ (Category.assoc u f g) x).symm =
      (inclFibre (F := F) R' (u ≫ f ≫ g)).map
        ((F.mapComp (overArrow f g).op.toLoc (overArrow u (f ≫ g)).op.toLoc).inv.toNatTrans.app x)) :
    (a.naturality u.op.toLoc).inv.toNatTrans.app ⟨⟨f⟩⟩ ≫
      (chartIso F a g x e (u ≫ f) _ (Category.assoc u f g)).hom =
    ((sliceExtension F).map u.op.toLoc).toFunctor.map (chartIso F a g x e f _ rfl).hom ≫
      (inclFibre (F := F) R' (u ≫ f ≫ g)).map
        ((F.mapComp (overArrow f g).op.toLoc (overArrow u (f ≫ g)).op.toLoc).inv.toNatTrans.app x) := by
  have ht := chart_comp a f u _ e.hom
    (eqToHom (congrArg (fun k => (⟨⟨k⟩⟩ : ULift.{1} (Discrete (R ⟶ Q)))) (Category.comp_id f).symm))
    (eqToHom (congrArg (fun k => (⟨⟨k⟩⟩ : ULift.{1} (Discrete (R' ⟶ Q)))) (Category.comp_id (u ≫ f)).symm))
  have hd := congrArg (fun z => z ≫ eqToHom (incl_pull_eq F (u ≫ f) g _ (Category.assoc u f g) x).symm) ht
  simp only [Category.assoc] at hd
  simp only [chartIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Iso.app_hom, Cat.Hom.toNatIso_hom]
  erw [pull_id_transport F f g x, ← hi]
  exact hd

set_option backward.isDefEq.respectTransparency false in
private theorem bChartIso_comp {Q R R' S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (a : (schemeStack Q).toSchPseudofunctor ⟶ sliceExtension F)
    (f : R ⟶ Q) (u : R' ⟶ R) (g : Q ⟶ S)
    (x : F.obj ⟨op (Over.mk g)⟩)
    (e : (a.app ⟨op Q⟩).toFunctor.obj ⟨⟨𝟙 Q⟩⟩ ≅ (inclFibre (F := F) Q g).obj x)
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S)) :
    (a.naturality u.op.toLoc).inv.toNatTrans.app ⟨⟨f⟩⟩ ≫
      (chartIso F a g x e (u ≫ f) _ (Category.assoc u f g)).hom =
    ((sliceExtension F).map u.op.toLoc).toFunctor.map (chartIso F a g x e f _ rfl).hom ≫
      (inclFibre (F := F) R' (u ≫ f ≫ g)).map
        ((F.mapComp (overArrow f g).op.toLoc (overArrow u (f ≫ g)).op.toLoc).inv.toNatTrans.app x) :=
  chart_transport F a f u g x e (scheme_comp F f u g x hG hS)

private theorem restrictDiagram {C D : Type*} [Category C] [Category D]
    (H : C ⥤ D) {x y s t : C} {x' y' s' t' : D}
    (e : x' ≅ H.obj x) (b : H.obj y ⟶ y')
    (d : x ≅ s) (j : y ≅ t) (d' : x' ≅ s') (j' : y' ≅ t')
    (l : s' ≅ H.obj s) (k : H.obj t ⟶ t') (a : s ⟶ t)
    (hc : H.map d.hom ≫ l.inv = e.inv ≫ d'.hom)
    (hb : b ≫ j'.hom = H.map j.hom ≫ k) :
    d'.hom ≫ (l.hom ≫ H.map a ≫ k) ≫ j'.inv =
      e.hom ≫ H.map (d.hom ≫ a ≫ j.inv) ≫ b := by
  have hn : e.hom ≫ H.map d.hom = d'.hom ≫ l.hom := by
    rw [← cancel_mono l.inv, Category.assoc, hc, e.hom_inv_id_assoc,
      Category.assoc, l.hom_inv_id, Category.comp_id]
  apply (cancel_mono j'.hom).mp
  simp only [Category.assoc, j'.inv_hom_id, Category.comp_id, hb, Functor.map_comp]
  rw [← Category.assoc (H.map j.inv), ← Functor.map_comp, j.inv_hom_id,
    H.map_id, Category.id_comp, ← Category.assoc e.hom, hn, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem coh_pull {C : Type*} [Category C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (cf : ∀ (R : C) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (Q.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hcf : ∀ (R R' : C) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cf R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map
          (((q.naturality fOver.op.toLoc).inv.toNatTrans).app x) =
      ((Q.naturality f.op.toLoc).inv.toNatTrans).app ((inclFibre (F := F) R g).obj x) ≫
        (Q.app ⟨op R'⟩).toFunctor.map
          (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (cf R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    {R R' : C} (u : R' ⟶ R) (g : R ⟶ S)
    (y : F.obj ⟨op (Over.mk g)⟩) :
    let k := overArrow u g
    ((sliceExtension G).map u.op.toLoc).toFunctor.map ((cf R g).hom.app y) ≫
        (inclFibre (F := G) R' (u ≫ g)).map ((q.naturality k.op.toLoc).inv.toNatTrans.app y) =
      (Q.naturality u.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj y) ≫
        (cf R' (u ≫ g)).hom.app ((F.map k.op.toLoc).toFunctor.obj y) := by
  intro k
  have hh := hcf R R' u g y
  dsimp only [eqToIso.hom, eqToHom_refl] at hh
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
private theorem inclDiagram {C : Type*} [Category C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (cf : ∀ (R : C) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (Q.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hcf : ∀ (R R' : C) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cf R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map
          (((q.naturality fOver.op.toLoc).inv.toNatTrans).app x) =
      ((Q.naturality f.op.toLoc).inv.toNatTrans).app ((inclFibre (F := F) R g).obj x) ≫
        (Q.app ⟨op R'⟩).toFunctor.map
          (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (cf R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    {R R' : C} (u : R' ⟶ R) (g : R ⟶ S)
    (y : F.obj ⟨op (Over.mk g)⟩) {t : G.obj ⟨op (Over.mk g)⟩}
    (a : (q.app ⟨op (Over.mk g)⟩).toFunctor.obj y ⟶ t)
    {t' : G.obj ⟨op (Over.mk (u ≫ g))⟩}
    (k : (G.map (overArrow u g).op.toLoc).toFunctor.obj t ⟶ t')
    {z : (sliceExtension G).obj ⟨op R⟩} {z' : (sliceExtension G).obj ⟨op R'⟩}
    (j : z ≅ (inclFibre (F := G) R g).obj t)
    (j' : z' ≅ (inclFibre (F := G) R' (u ≫ g)).obj t')
    (bn : ((sliceExtension G).map u.op.toLoc).toFunctor.obj z ⟶ z')
    (hb : bn ≫ j'.hom = ((sliceExtension G).map u.op.toLoc).toFunctor.map j.hom ≫
        (inclFibre (F := G) R' (u ≫ g)).map k) :
    let H := ((sliceExtension G).map u.op.toLoc).toFunctor
    let v := inclFibre (F := G) R' (u ≫ g)
    let e := (Cat.Hom.toNatIso (Q.naturality u.op.toLoc)).app ((inclFibre (F := F) R g).obj y)
    let l := (Cat.Hom.toNatIso (q.naturality (overArrow u g).op.toLoc)).app y
    let m := (inclFibre (F := G) R g).map a
    let d := (cf R g).app y
    let d' := (cf R' (u ≫ g)).app ((F.map (overArrow u g).op.toLoc).toFunctor.obj y)
    let ma := (G.map (overArrow u g).op.toLoc).toFunctor.map a
    d'.hom ≫ v.map (l.hom ≫ ma ≫ k) ≫ j'.inv =
      e.hom ≫ H.map (d.hom ≫ m ≫ j.inv) ≫ bn := by
  intro H v e l m d d' ma
  have hm : H.map m = v.map ma := pull_map_inclFibre (F := G) u g a
  rw [v.map_comp, v.map_comp, ← hm]
  exact restrictDiagram H e bn d j d' j' (v.mapIso l) (v.map k) m (coh_pull q Q cf hcf u g y) hb

set_option backward.isDefEq.respectTransparency false in
private theorem chartDiagram {C : Type 1} [Category.{0} C] {S T R R' : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (h : IsCoherentSliceComparison rfl rfl q Q)
    (b : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)) ⟶ sliceExtension G)
    (f : R ⟶ T) (u : R' ⟶ R) (g : T ⟶ S)
    (x : G.obj ⟨op (Over.mk g)⟩)
    (e : (b.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ ≅ (inclFibre (F := G) T g).obj x)
    (y : F.obj ⟨op (Over.mk (f ≫ g))⟩)
    (a : (q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj y ≅
      (G.map (overArrow f g).op.toLoc).toFunctor.obj x)
    (hb : (b.naturality u.op.toLoc).inv.toNatTrans.app ⟨⟨f⟩⟩ ≫
      (chartIso G b g x e (u ≫ f) _ (Category.assoc u f g)).hom =
    ((sliceExtension G).map u.op.toLoc).toFunctor.map (chartIso G b g x e f _ rfl).hom ≫
      (inclFibre (F := G) R' (u ≫ f ≫ g)).map
        ((G.mapComp (overArrow f g).op.toLoc (overArrow u (f ≫ g)).op.toLoc).inv.toNatTrans.app x)) :
    let cf := fibreChoice q Q h
    let v := overArrow u (f ≫ g)
    let y' := (F.map v.op.toLoc).toFunctor.obj y
    let a' := (Cat.Hom.toNatIso (q.naturality v.op.toLoc)).app y ≪≫
      (G.map v.op.toLoc).toFunctor.mapIso a ≪≫
      ((Cat.Hom.toNatIso (G.mapComp (overArrow f g).op.toLoc v.op.toLoc)).app x).symm
    ((cf R' (u ≫ f ≫ g)).app y' ≪≫ (inclFibre (F := G) R' (u ≫ f ≫ g)).mapIso a' ≪≫
        (chartIso G b g x e (u ≫ f) _ (Category.assoc u f g)).symm).hom =
      (Q.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R (f ≫ g)).obj y) ≫
        ((sliceExtension G).map u.op.toLoc).toFunctor.map
          ((cf R (f ≫ g)).app y ≪≫ (inclFibre (F := G) R (f ≫ g)).mapIso a ≪≫
            (chartIso G b g x e f _ rfl).symm).hom ≫
        (b.naturality u.op.toLoc).inv.toNatTrans.app ⟨⟨f⟩⟩ := by
  intro cf v y' a'
  have hc := h
  unfold IsCoherentSliceComparison at hc
  dsimp only at hc
  exact inclDiagram q Q cf (Classical.choose_spec hc) u (f ≫ g) y a.hom
    ((G.mapComp (overArrow f g).op.toLoc v.op.toLoc).inv.toNatTrans.app x)
    (chartIso G b g x e f _ rfl) (chartIso G b g x e (u ≫ f) _ (Category.assoc u f g))
    ((b.naturality u.op.toLoc).inv.toNatTrans.app ⟨⟨f⟩⟩) hb

set_option backward.isDefEq.respectTransparency false in
private theorem chartPoint_map {S T R R' : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (h : IsCoherentSliceComparison rfl rfl q Q)
    (b : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension G)
    (g : T ⟶ S) (x : G.obj ⟨op (Over.mk g)⟩)
    (e : (b.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ ≅ (inclFibre (F := G) T g).obj x)
    (W : SpaceRep Q b)
    (f : R ⟶ T) (u : R' ⟶ R)
    (y : F.obj ⟨op (Over.mk (f ≫ g))⟩)
    (a : (q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj y ≅
      (G.map (overArrow f g).op.toLoc).toFunctor.obj x)
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨V⟩))
    (hS : G.IsStack (Scheme.fppfTopology.over S)) :
    W.space.map u.op (W.pointOf (chartPoint q Q h b g x e f _ rfl y a)) =
      W.pointOf (chartPoint q Q h b g x e (u ≫ f) _ (Category.assoc u f g)
        ((F.map (overArrow u (f ≫ g)).op.toLoc).toFunctor.obj y)
        ((Cat.Hom.toNatIso (q.naturality (overArrow u (f ≫ g)).op.toLoc)).app y ≪≫
          (G.map (overArrow u (f ≫ g)).op.toLoc).toFunctor.mapIso a ≪≫
          ((Cat.Hom.toNatIso (G.mapComp (overArrow f g).op.toLoc
            (overArrow u (f ≫ g)).op.toLoc)).app x).symm)) := by
  rw [← W.pointOf_restrict]
  symm
  refine congrArg (fun j => W.pointOf (b := op R') ⟨(inclFibre (F := F) R' (u ≫ f ≫ g)).obj
    ((F.map (overArrow u (f ≫ g)).op.toLoc).toFunctor.obj y), ⟨⟨u ≫ f⟩⟩, j⟩) (Iso.ext ?_)
  exact chartDiagram q Q h b f u g x e y a (bChartIso_comp G b f u g x e hG hS)

set_option backward.isDefEq.respectTransparency false in
private theorem slicePoint_map (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (W : SpaceRep (qOf Y n β h).left b.map)
    {R R' : Scheme.{0}}
    (f : R ⟶ b.U) (u : R' ⟶ R)
    (y : (Mn1 Y n β).obj ⟨op (Over.mk (f ≫ (gQOf Y n β b)))⟩)
    (a : ((qSliceOf Y n β h).app ⟨op (Over.mk (f ≫ (gQOf Y n β b)))⟩).toFunctor.obj y ≅ ((Mn Y n β).map
        (overArrow f (gQOf Y n β b)).op.toLoc).toFunctor.obj (ξQOf Y n β b)) :
    W.space.map u.op (W.pointOf (slicePoint Y n β h b f _ rfl y a)) =
      W.pointOf (slicePoint Y n β h b (u ≫ f) _ (Category.assoc u f (gQOf Y n β b)) ((((Mn1 Y n β).map
          (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc).toFunctor).obj y) (((Cat.Hom.toNatIso
          ((qSliceOf Y n β h).naturality (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc)).app y ≪≫
          (((Mn Y n β).map (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc).toFunctor).mapIso a ≪≫
          ((Cat.Hom.toNatIso (((Mn Y n β).mapComp (overArrow f (gQOf Y n β b)).op.toLoc (overArrow u (f ≫
          (gQOf Y n β b))).op.toLoc))).app (ξQOf Y n β b)).symm))) := by
  rw [slicePoint_chart, slicePoint_chart]
  exact chartPoint_map (S := Spec (.of ℂ)) (T := b.U) (R := R) (R' := R') (F := Mn1 Y n β) (G := Mn Y n β)
    (qSliceOf Y n β h) (qTransport Y n β h) (qComparison Y n β h) (bTransport Y n β b)
    (gQOf Y n β b) (ξQOf Y n β b) (bEta Y n β b)
    (chartRep Y n β b h W) f u y a (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)

set_option backward.isDefEq.respectTransparency false in
private theorem theta_pull (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    {R R' : Scheme.{0}}
    (f : R ⟶ b.U) (u : R' ⟶ R)
    (y : (Mn1 Y n β).obj ⟨op (Over.mk (f ≫ (gQOf Y n β b)))⟩) :
    let d := ((thetaEChoice Y n β h).hom.as.app ⟨op (Over.mk (f ≫ (gQOf Y n β b)))⟩).toNatTrans.app
        (ULiftHom.objUp.{1,0} y)
    let d' := ((thetaEChoice Y n β h).hom.as.app ⟨op (Over.mk (u ≫ (f ≫ (gQOf Y n β b))))⟩).toNatTrans.app
        (ULiftHom.objUp.{1,0} ((((Mn1 Y n β).map (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc).toFunctor).obj y))
    let w := ((eFirstOf Y n β h).naturality (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc).hom.toNatTrans.app
        (ULiftHom.objUp.{1,0} y)
    d'.down ≫ ((qSliceOf Y n β h).naturality (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc).hom.toNatTrans.app y =
      w.fst.down ≫ (((Mn Y n β).map (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc).toFunctor).map d.down := by
  intro d d' w
  have hs := modification_naturality_app (thetaEChoice Y n β h).hom.as (overArrow u (f ≫
      (gQOf Y n β b))).op.toLoc (ULiftHom.objUp.{1,0} y)
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, liftStrongTrans_naturality] at hs
  change d' ≫ (𝟙 _ ≫ ULift.up (((qSliceOf Y n β h).naturality (overArrow u (f ≫
      (gQOf Y n β b))).op.toLoc).hom.toNatTrans.app y) ≫ 𝟙 _) =
    (w.fst ≫ 𝟙 _) ≫ ULift.up ((((Mn Y n β).map (overArrow u (f ≫
        (gQOf Y n β b))).op.toLoc).toFunctor).map d.down) at hs
  rw [Category.id_comp, Category.comp_id, Category.comp_id] at hs
  exact congrArg ULift.down hs

set_option backward.isDefEq.respectTransparency false in
private theorem psi_map (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    {R R' : Scheme.{0}}
    (f : R ⟶ b.U) (u : R' ⟶ R)
    (y : (Mn1 Y n β).obj ⟨op (Over.mk (f ≫ (gQOf Y n β b)))⟩)
    (a : ((qSliceOf Y n β h).app ⟨op (Over.mk (f ≫ (gQOf Y n β b)))⟩).toFunctor.obj y ≅ ((Mn Y n β).map
        (overArrow f (gQOf Y n β b)).op.toLoc).toFunctor.obj (ξQOf Y n β b)) :
    psiFromSlice Y n β h b (u ≫ f) _ (Category.assoc u f (gQOf Y n β b)) ((((Mn1 Y n β).map (overArrow u (f ≫
        (gQOf Y n β b))).op.toLoc).toFunctor).obj y) (((Cat.Hom.toNatIso ((qSliceOf Y n β h).naturality
        (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc)).app y ≪≫ (((Mn Y n β).map (overArrow u (f ≫
        (gQOf Y n β b))).op.toLoc).toFunctor).mapIso a ≪≫ ((Cat.Hom.toNatIso (((Mn Y n β).mapComp
        (overArrow f (gQOf Y n β b)).op.toLoc (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc))).app
        (ξQOf Y n β b)).symm)) = u ≫ psiFromSlice Y n β h b f _ rfl y a := by
  let t := ((eFirstOf Y n β h).app ⟨op (Over.mk (f ≫ (gQOf Y n β b)))⟩).toFunctor.obj (ULiftHom.objUp.{1,0} y)
  let t' := ((eFirstOf Y n β h).app ⟨op (Over.mk (u ≫ (f ≫ (gQOf Y n β b))))⟩).toFunctor.obj
      (ULiftHom.objUp.{1,0} ((((Mn1 Y n β).map (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc).toFunctor).obj y))
  let w := ((eFirstOf Y n β h).naturality (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc).hom.toNatTrans.app
      (ULiftHom.objUp.{1,0} y)
  let d := ((thetaEChoice Y n β h).hom.as.app ⟨op (Over.mk (f ≫ (gQOf Y n β b)))⟩).toNatTrans.app
      (ULiftHom.objUp.{1,0} y)
  let d' := ((thetaEChoice Y n β h).hom.as.app ⟨op (Over.mk (u ≫ (f ≫ (gQOf Y n β b))))⟩).toNatTrans.app
      (ULiftHom.objUp.{1,0} ((((Mn1 Y n β).map (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc).toFunctor).obj y))
  let m : (show (Mn Y n β).obj ⟨op (Over.mk (f ≫ gQOf Y n β b))⟩ from t.fst) ⟶ ((Mn Y n β).map (overArrow f
      (gQOf Y n β b)).op.toLoc).toFunctor.obj ((ξQOf Y n β b)) := d.down ≫ a.hom
  have hm : d'.down ≫ (((Cat.Hom.toNatIso ((qSliceOf Y n β h).naturality (overArrow u (f ≫
      (gQOf Y n β b))).op.toLoc)).app y ≪≫ (((Mn Y n β).map (overArrow u (f ≫
      (gQOf Y n β b))).op.toLoc).toFunctor).mapIso a ≪≫ ((Cat.Hom.toNatIso (((Mn Y n β).mapComp (overArrow f
      (gQOf Y n β b)).op.toLoc (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc))).app (ξQOf Y n β b)).symm)).hom
      = w.fst.down ≫ (((Mn Y n β).map (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc).toFunctor).map m ≫
      (((Mn Y n β).mapComp (overArrow f (gQOf Y n β b)).op.toLoc (overArrow u (f ≫
      (gQOf Y n β b))).op.toLoc)).inv.toNatTrans.app ((ξQOf Y n β b)) := by
    have hh := theta_pull Y n β h b f u y
    dsimp only at hh
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, m, Functor.map_comp,
      Category.assoc]
    erw [← Category.assoc d'.down, hh, Category.assoc]

  have hp : ((((Mn Y n β).map (overArrow u (f ≫
      (gQOf Y n β b))).op.toLoc).toFunctor).map m).hom.iso.hom.hom.curve.hom ≫
      pullback.fst (pullback.snd (POf Y n β b).toBase f) u =
      pullback.fst t.fst.obj.of.obj.curve.toBase u ≫ m.hom.iso.hom.hom.curve.hom :=
    by
      change ((markedMapPull Y.structureMap n (overArrow u (f ≫ gQOf Y n β b))).map
        m.hom).iso.hom.hom.curve.hom ≫ _ = _
      simp only [markedMapPull, Functor.core_map_iso_hom, ObjectProperty.lift_map,
        ObjectProperty.homMk_hom, Functor.comp_map, ObjectProperty.ι_map,
        PrestableMap.pullbackFunctor_map]
      erw [PrestableMap.postcompFunctor_map_curve, PrestableMap.pullbackMap_curve]
      exact (PointedPrestableFamily.isPullback_pullbackMap_hom u m.hom.iso.hom.hom.curve).w.symm
  have hi : ((((Mn Y n β).mapComp (overArrow f (gQOf Y n β b)).op.toLoc (overArrow u (f ≫
      (gQOf Y n β b))).op.toLoc)).inv.toNatTrans.app (ξQOf Y n β b)).hom.iso.hom.hom.curve.hom ≫
      pullback.fst (POf Y n β b).toBase (u ≫ f) =
      pullback.fst (pullback.snd (POf Y n β b).toBase f) u ≫ pullback.fst (POf Y n β b).toBase f :=
    by
      change ((markedMapPullComp Y.structureMap n (overArrow f (gQOf Y n β b))
        (overArrow u (f ≫ gQOf Y n β b))).inv.app (ξQOf Y n β b).obj).iso.hom.hom.curve.hom ≫ _ = _
      simp only [markedMapPullComp, NatIso.ofComponents_inv_app, Core.isoMk_inv_iso, Iso.symm_hom]
      erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, PrestableMap.isoMk_inv_curve,
        Iso.symm_inv, PointedPrestableFamily.pullbackCompIso_hom_hom]
      exact pullbackLeftPullbackSndIso_hom_fst (POf Y n β b).toBase f u
  unfold psiFromSlice
  dsimp only
  simp only [Iso.trans_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom, Functor.mapIso_hom]
  change secChoice Y n β _ t' ≫ (d'.down ≫ (((Cat.Hom.toNatIso ((qSliceOf Y n β h).naturality (overArrow u
      (f ≫ (gQOf Y n β b))).op.toLoc)).app y ≪≫ (((Mn Y n β).map (overArrow u (f ≫
      (gQOf Y n β b))).op.toLoc).toFunctor).mapIso a ≪≫ ((Cat.Hom.toNatIso (((Mn Y n β).mapComp (overArrow f
      (gQOf Y n β b)).op.toLoc (overArrow u (f ≫ (gQOf Y n β b))).op.toLoc))).app
      (ξQOf Y n β b)).symm)).hom).hom.iso.hom.hom.curve.hom ≫
    pullback.fst (POf Y n β b).toBase (u ≫ f) =
      u ≫ secChoice Y n β _ t ≫ m.hom.iso.hom.hom.curve.hom ≫ pullback.fst (POf Y n β b).toBase f
  rw [hm, curve_hom_comp Y n β, curve_hom_comp Y n β, Category.assoc, Category.assoc, hi,
    ← Category.assoc ((((Mn Y n β).map (overArrow u (f ≫
        (gQOf Y n β b))).op.toLoc).toFunctor).map m).hom.iso.hom.hom.curve.hom, hp, Category.assoc,
    ← Category.assoc (secChoice Y n β _ t'), secChoice_hom Y n β _ t' _ w,
    ← Category.assoc (secChoice Y n β _ _)]
  have hs := secChoice_map Y n β (overArrow u (f ≫ (gQOf Y n β b))) t
  exact (congrArg (fun j => j ≫ m.hom.iso.hom.hom.curve.hom ≫
    pullback.fst (POf Y n β b).toBase f) hs).trans (Category.assoc u _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem point_formula (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (W : SpaceRep (qOf Y n β h).left b.map)
    {R : Scheme.{0}}
    (x : W.space.obj (op R)) :
    ∃ c : R ⟶ (POf Y n β b).total, c ≫ (POf Y n β b).toBase = W.toBase.app (op R) x ∧
      ∀ (f' : R ⟶ b.U) (g' : R ⟶ Spec (.of ℂ)) (l : f' ≫ (gQOf Y n β b) = g')
        (z : (Mn1 Y n β).obj ⟨op (Over.mk g')⟩)
        (e : ((qSliceOf Y n β h).app ⟨op (Over.mk g')⟩).toFunctor.obj z ≅
          ((Mn Y n β).map (Over.homMk f' l : Over.mk g' ⟶ Over.mk (gQOf Y n β b)).op.toLoc).toFunctor.obj
              (ξQOf Y n β b)),
        x = W.pointOf (slicePoint Y n β h b f' g' l z e) ↔ c = psiFromSlice Y n β h b f' g' l z e := by
  obtain ⟨k, z, e, rfl⟩ := presentPoint Y n β h b W x
  refine ⟨psiFromSlice Y n β h b k _ rfl z e, ?_, ?_⟩
  · erw [W.toBase_pointOf]
    exact psiFromSlice_comp_toBase Y n β h b _ _ _ _ _
  intro k' l hl z' e'
  subst l
  by_cases hk : k = k'
  · subst k'
    exact point_eq_iff Y n β h b W k _ rfl z e e'
  constructor
  · intro he
    have hh := congrArg (W.toBase.app (op R)) he
    erw [W.toBase_pointOf, W.toBase_pointOf] at hh
    exact (hk hh).elim
  · intro he
    have hh := congrArg (fun j => j ≫ (POf Y n β b).toBase) he
    rw [psiFromSlice_comp_toBase, psiFromSlice_comp_toBase] at hh
    exact (hk hh).elim

private theorem point_iso (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (W : SpaceRep (qOf Y n β h).left b.map) :
    ∃ e : W.space ≅ yoneda.obj (POf Y n β b).total, e.hom ≫ yoneda.map (POf Y n β b).toBase = W.toBase ∧
      ∀ {S : Scheme.{0}} (k : S ⟶ b.U) (l : S ⟶ Spec (.of ℂ)) (hl : k ≫ (gQOf Y n β b) = l)
        (z : (Mn1 Y n β).obj ⟨op (Over.mk l)⟩)
        (d : ((qSliceOf Y n β h).app ⟨op (Over.mk l)⟩).toFunctor.obj z ≅
          ((Mn Y n β).map (Over.homMk k hl : Over.mk l ⟶ Over.mk (gQOf Y n β b)).op.toLoc).toFunctor.obj
              (ξQOf Y n β b)),
        e.hom.app (op S) (W.pointOf (slicePoint Y n β h b k l hl z d)) = psiFromSlice Y n β h b k l hl z d := by
  choose c hc he using fun (S : Scheme.{0}) (x : W.space.obj (op S)) =>
    point_formula Y n β h b W x
  have ev {S : Scheme.{0}} (k : S ⟶ b.U) (l : S ⟶ Spec (.of ℂ)) (hl : k ≫ (gQOf Y n β b) = l)
      (z : (Mn1 Y n β).obj ⟨op (Over.mk l)⟩)
      (d : ((qSliceOf Y n β h).app ⟨op (Over.mk l)⟩).toFunctor.obj z ≅
        ((Mn Y n β).map (Over.homMk k hl : Over.mk l ⟶ Over.mk (gQOf Y n β b)).op.toLoc).toFunctor.obj
            (ξQOf Y n β b)) :
      c S (W.pointOf (slicePoint Y n β h b k l hl z d)) = psiFromSlice Y n β h b k l hl z d :=
    (he S _ k l hl z d).mp rfl
  let j : W.space ⟶ yoneda.obj (POf Y n β b).total :=
    { app := fun S => ↾(c S.unop)
      naturality := by
        intro S S' v
        apply ConcreteCategory.hom_ext
        intro x
        change c S'.unop (W.space.map v x) = v.unop ≫ c S.unop x
        obtain ⟨k, z, d, rfl⟩ := presentPoint Y n β h b W x
        erw [slicePoint_map Y n β h b W k v.unop z d, ev, ev, psi_map] }
  have : ∀ S, IsIso (j.app S) := by
    intro S
    apply (isIso_iff_bijective _).mpr
    constructor
    · intro x x' hx
      change c S.unop x = c S.unop x' at hx
      obtain ⟨k, z, d, rfl⟩ := presentPoint Y n β h b W x'
      rw [ev] at hx
      exact (he _ _ _ _ _ _ _).mpr hx
    · intro v
      change S.unop ⟶ (POf Y n β b).total at v
      obtain ⟨z, d, hd⟩ := point_surj Y n β h b (v ≫ (POf Y n β b).toBase) _ rfl v rfl
      exact ⟨W.pointOf (slicePoint Y n β h b _ _ rfl z d), (ev _ _ rfl z d).trans hd⟩
  have := NatIso.isIso_of_isIso_app j
  refine ⟨asIso j, ?_, fun k l hl z d => ev k l hl z d⟩
  apply NatTrans.ext
  funext S
  apply ConcreteCategory.hom_ext
  intro x
  exact hc S.unop x

set_option backward.isDefEq.respectTransparency false in
private theorem marking_lift (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (i : Fin n) (s : ForgettingMarkedSection Y n β h i) :
    ∃ (z : (Mn1 Y n β).obj ⟨op (Over.mk (gQOf Y n β b))⟩),
      Nonempty ((s.hom.left.app ⟨op b.U⟩).toFunctor.obj (atlasPoint Y n β b) ≅
        (inclFibre (F := Mn1 Y n β) b.U (gQOf Y n β b)).obj z) ∧
      let t := ((eFirstOf Y n β h).app ⟨op (Over.mk (gQOf Y n β b))⟩).toFunctor.obj (ULiftHom.objUp.{1,0} z)
      secChoice Y n β (Over.mk (gQOf Y n β b)) t = t.fst.obj.of.obj.curve.marking i := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n + 1) β
  obtain ⟨σ, ⟨l⟩, hc⟩ := s.isLift
  unfold IsCoherentSliceComparison at hc
  dsimp only at hc
  let v := Classical.choose hc b.U (gQOf Y n β b)
  let z := (σ.app ⟨op (Over.mk (gQOf Y n β b))⟩).toFunctor.obj (ξQOf Y n β b)
  refine ⟨z, ⟨(s.hom.left.app ⟨op b.U⟩).toFunctor.mapIso
    (eqToIso (SliceExtension.mk_eta (atlasPoint Y n β b)).symm) ≪≫ v.app (ξQOf Y n β b)⟩, ?_⟩
  intro t
  let e := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l
    ⟨op (Over.mk (gQOf Y n β b))⟩)).app (ULiftHom.objUp.{1,0} (ξQOf Y n β b))
  have hh := secChoice_hom Y n β (Over.mk (gQOf Y n β b)) _ t e.inv
  rw [secChoice_mark, PointedPrestableFamily.Hom.marking_comp_hom] at hh
  exact hh.symm

set_option backward.isDefEq.respectTransparency false in
private theorem marking_point (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : β ≠ 0 ∨ 3 ≤ n)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (i : Fin n) (s : ForgettingMarkedSection Y n β h i) :
    ∃ (z : (Mn1 Y n β).obj ⟨op (Over.mk (gQOf Y n β b))⟩)
      (d : ((qSliceOf Y n β h).app ⟨op (Over.mk (gQOf Y n β b))⟩).toFunctor.obj z ≅
        ((Mn Y n β).map (Over.homMk (𝟙 b.U) (Category.id_comp (gQOf Y n β b)) :
          Over.mk (gQOf Y n β b) ⟶ Over.mk (gQOf Y n β b)).op.toLoc).toFunctor.obj (ξQOf Y n β b)),
      psiFromSlice Y n β h b (𝟙 b.U) (gQOf Y n β b) (Category.id_comp (gQOf Y n β b)) z d =
          (POf Y n β b).marking i ∧
      Nonempty ((s.hom.left.app ⟨op b.U⟩).toFunctor.obj (atlasPoint Y n β b) ≅
        (inclFibre (F := Mn1 Y n β) b.U (gQOf Y n β b)).obj z) := by
  obtain ⟨z, ⟨w⟩, ht⟩ := marking_lift Y n β h b i s
  let ε := Classical.choice (forgettingSection_retraction_iso Y n β h i s)
  let d := (inclFibre (F := Mn Y n β) b.U (gQOf Y n β b)).preimageIso (((qCohFun Y n β h b.U
      (gQOf Y n β b)).app z).symm ≪≫
    ((((qOf Y n β h).left).app ⟨op b.U⟩).toFunctor.mapIso w).symm ≪≫
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ε ⟨op b.U⟩)).app
      (atlasPoint Y n β b) ≪≫ bChartIso Y n β b (𝟙 b.U) (gQOf Y n β b) (Category.id_comp (gQOf Y n β b)))
  refine ⟨z, d, ?_, ⟨w⟩⟩
  dsimp only at ht
  unfold psiFromSlice
  dsimp only
  erw [ht, ← Category.assoc, PointedPrestableFamily.Hom.marking_comp_hom]
  exact ((POf Y n β b).pullback_marking_fst (𝟙 b.U) i).trans (Category.id_comp _)

/-- Given an atlas `b` of `M_{0,n}(Y,β)`, the first-marking forgetful morphism `q` pulls back
along `b` to the universal curve of the family classified by `b`, and the marked section `s i`
identifies with the `i`-th marking of that curve. -/
theorem forgettingSection_curveAtlas_square
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (s : ForgettingMarkedSection Y n β hStable i)
    (b : SmoothAtlas (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    letI := degreeStableMapProperty_isClosed Y n β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    let a : (sliceExtension Mn).obj ⟨op b.U⟩ :=
      (b.map.app ⟨op b.U⟩).toFunctor.obj ⟨⟨𝟙 b.U⟩⟩
    let gQ : b.U ⟶ Spec (.of ℂ) := SliceExtension.g a
    let ξQ : Mn.obj ⟨op (Over.mk gQ)⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
    let P := ξQ.obj.of.obj.curve
    ∃ (cQ : StackInGroupoids.Hom (schemeStack P.total) M'.X),
      IsTwoCartesian cQ (schemeStackMap P.toBase) q.left b.map ∧
      Nonempty (
        (show (schemeStack b.U).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from b.map) ≫
          (show M.X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor from s.hom.left) ≅
        (show (schemeStack b.U).toSchPseudofunctor ⟶ (schemeStack P.total).toSchPseudofunctor
          from schemeStackMap (P.marking i)) ≫
          (show (schemeStack P.total).toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor from cQ)) := by
  intro Mn M M' q a gQ ξQ P
  obtain ⟨W, _⟩ := (actualStabilizationStableRange_morphism_properties Y n β hStable).1.2.2
    b.U b.map
  obtain ⟨e, he, ev⟩ := point_iso Y n β hStable b W
  let cQ : StackInGroupoids.Hom (schemeStack P.total) M'.X :=
    (ofPresheafHom e.inv : (schemeStack P.total).toSchPseudofunctor ⟶
      Pseudofunctor.ofPresheaf.{1} W.space) ≫ W.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{1,0} q.left b.map
  refine ⟨cQ, ?_, ?_⟩
  · have hbase : yoneda.preimage (e.inv ≫ W.toBase) = P.toBase := by
      erw [← he, e.inv_hom_id_assoc, Functor.preimage_map]
    have hh := spaceRep_isTwoCartesian q.left b.map W e.symm
    change IsTwoCartesian cQ (schemeStackMap (yoneda.preimage (e.inv ≫ W.toBase))) q.left b.map at hh
    rw [hbase] at hh
    exact hh
  obtain ⟨z, d, hd, ⟨w⟩⟩ := marking_point Y n β hStable b i s
  let t := slicePoint Y n β hStable b (𝟙 b.U) gQ (Category.id_comp gQ) z d
  have ht : e.hom.app (op b.U) (W.pointOf t) = P.marking i :=
    (ev _ _ _ z d).trans hd
  have hi : W.pointOf t = e.inv.app (op b.U) (𝟙 b.U ≫ P.marking i) := by
    rw [Category.id_comp, ← ht]
    exact (ConcreteCategory.congr_hom (e.hom_inv_id_app (op b.U)) (W.pointOf t)).symm
  obtain ⟨v⟩ := (W.pointOf_eq_iff (c := t)
    (d := W.objOf (e.inv.app (op b.U) (𝟙 b.U ≫ P.marking i)))).mp
      (by rw [W.pointOf_objOf, hi])
  refine ⟨strongTrans_iso_of_schemeStack_id _ _ (w ≪≫ ?_)⟩
  change t.fst ≅ ((W.bicategoricalEquivalence.hom.app ⟨op b.U⟩).toFunctor.obj
    ⟨⟨e.inv.app (op b.U) (𝟙 b.U ≫ P.marking i)⟩⟩).fst
  erw [W.bicategoricalEquivalence_hom_app_obj]
  exact (CategoricalPullback.π₁ _ _).mapIso v

end HodgeAtoms.Stack
