module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.target_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_inclusion
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.def.stack_layer.fiberwise_equiv_of_total_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.closed_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.base_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.degree_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_eval
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open scoped Classical

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
  smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

theorem stableMapPieceComparison {B B' C D Y Z : Scheme.{0}} {n : ℕ}
    {p : Y ⟶ B} {q : Z ⟶ C} {r : Y ⟶ D}
    {P : (markedMapSlicePseudofunctor p n).ObjectProperty} [P.IsClosedUnderMapObj]
    {Q : (markedMapSlicePseudofunctor q n).ObjectProperty} [Q.IsClosedUnderMapObj]
    {R : (markedMapSlicePseudofunctor r n).ObjectProperty} [R.IsClosedUnderMapObj]
    {u : Z ⟶ Y} {S X : SchPseudofunctor.{0}}
    {Φ : S ⟶ sliceExtension P.fullsubcategory}
    {b : S ⟶ sliceExtension R.fullsubcategory}
    {G : X ⟶ sliceExtension Q.fullsubcategory}
    (i : B' ⟶ B) (p' : Z ⟶ B') (hu : u ≫ p = p' ≫ i) (m : Fin n)
    (c : MarkedFamilyComparison P R Φ b (𝟙 _))
    (g : X ⟶ S) (g₀ : X ⟶ sliceExtension R.fullsubcategory)
    (e : g ≫ b ≅ g₀)
    (hk : MarkedFamilyComparison R Q g₀ G u)
    (t : S ⟶ St[schemeStack B])
    (et : Φ ≫ sliceToBase P.fullsubcategory ≅ t) :
    ∀ (T : Scheme.{0}) (x : X.obj ⟨op T⟩),
      ((schemeStackMap i).app ⟨op T⟩).toFunctor.essImage
        ((t.app ⟨op T⟩).toFunctor.obj ((g.app ⟨op T⟩).toFunctor.obj x)) := by
  have d := ((MarkedFamilyComparison.iso_iff R m (g ≫ b) g₀).mpr ⟨e⟩).comp hk (Category.comp_id u)
  have h := (c.precomp g).comp d (Category.comp_id u)
  exact markedFamilyBaseFactor i p' hu m h (g ≫ t) ((α_ g Φ _) ≪≫ whiskerLeftIso g et)

theorem liftStackMapWithEvaluation {N W M : StackOver SC} {Y : SchPseudofunctor.{0}}
    (f : St[W.X] ⟶ St[M.X]) (g : St[N.X] ⟶ St[M.X])
    (ff : ∀ T, (f.app T).toFunctor.Faithful)
    (fg : ∀ T, (g.app T).toFunctor.Full ∧ (g.app T).toFunctor.Faithful)
    (C : (St[N.X] ⟶ St[M.X]) → Prop) (hc : ∀ l, (l ≅ g) → C l)
    (ev : St[M.X] ⟶ Y) (d : St[N.X] ⟶ Y) (e : Nonempty (g ≫ ev ≅ d))
    (lift : ∃ h : StackOver.Hom N W, Nonempty (((show St[N.X] ⟶ St[W.X] from h.left) ≫ f) ≅ g)) :
    ∃ h : StackOver.Hom N W,
      (∀ T, (h.left.app T).toFunctor.Full ∧ (h.left.app T).toFunctor.Faithful) ∧
      C ((show St[N.X] ⟶ St[W.X] from h.left) ≫ f) ∧
      Nonempty (((show St[N.X] ⟶ St[W.X] from h.left) ≫ f) ≫ ev ≅ d) := by
  obtain ⟨h,⟨eh⟩⟩ := lift
  let l : St[N.X] ⟶ St[W.X] := h.left
  exact ⟨h,fullFaithfulOfCompositeIso l f g ff fg eh,hc _ eh,
    ⟨whiskerRightIso (B := SchPseudofunctor.{0}) eh ev ≪≫ e.some⟩⟩

noncomputable def degreeAsSlice (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over)) {X : SchPseudofunctor.{0}}
    (g : X ⟶ St[(stableMapDMRealization V n β).X]) :
    X ⟶ sliceExtension (degreeStableMapProperty V n β).fullsubcategory := g

theorem degreeAsSlice_unit (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over)) {X : SchPseudofunctor.{0}}
    (g : X ⟶ St[(stableMapDMRealization V n β).X]) :
    Nonempty (g ≫ degreeAsSlice V n β (𝟙 _) ≅ degreeAsSlice V n β g) :=
  ⟨ρ_ g⟩

theorem degreeAsSlice_iso (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over)) {X : SchPseudofunctor.{0}}
    (g h : X ⟶ St[(stableMapDMRealization V n β).X]) (e : g ≅ h) :
    Nonempty (degreeAsSlice V n β g ≅ degreeAsSlice V n β h) :=
  ⟨e⟩

def degreeMapComparison (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (γ : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (g : St[(stableMapDMRealization V' n γ).X] ⟶ St[(stableMapDMRealization V n β).X]) : Prop :=
  MarkedFamilyComparison (X := St[(stableMapDMRealization V' n γ).X])
    (degreeStableMapProperty V n β) (degreeStableMapProperty V' n γ) (degreeAsSlice V n β g) (degreeAsSlice V' n γ (𝟙 _)) j.left

theorem stableMapBaseTest {B B' : Scheme.{0}} (i : B' ⟶ B)
    (V V' : SmoothProjectiveComplexVariety)
    (p : V.scheme ⟶ B) (p' : V'.scheme ⟶ B')
    (j : V'.over ⟶ V.over) [AlgebraicGeometry.IsClosedImmersion j.left]
    (hu : j.left ≫ p = p' ≫ i) (n : ℕ) (m : Fin n)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (γ : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (t : St[(stableMapDMRealization V n β).X] ⟶ St[schemeStack B])
    (Φ : St[(stableMapDMRealization V n β).X] ⟶ sliceExtension (stableMapSlicePseudofunctor p n))
    (et : Φ ≫ sliceToBase (stableMapSlicePseudofunctor p n) ≅ t)
    (c : MarkedFamilyComparison (X := St[(stableMapDMRealization V n β).X]) (stableMapObjectProperty p n) (degreeStableMapProperty V n β)
      Φ (degreeAsSlice V n β (𝟙 _)) (𝟙 _))
    (g : St[(stableMapDMRealization V' n γ).X] ⟶ St[(stableMapDMRealization V n β).X])
    (hg : degreeMapComparison V V' j n β γ g) :
    (∀ (T : Scheme.{0}) (x : St[(stableMapDMRealization V' n γ).X].obj ⟨op T⟩),
      ((schemeStackMap i).app ⟨op T⟩).toFunctor.essImage
        ((t.app ⟨op T⟩).toFunctor.obj ((g.app ⟨op T⟩).toFunctor.obj x))) ∧
    ∀ l : St[(stableMapDMRealization V' n γ).X] ⟶ St[(stableMapDMRealization V n β).X],
      (l ≅ g) → degreeMapComparison V V' j n β γ l := by
  constructor
  · exact stableMapPieceComparison (P := stableMapObjectProperty p n)
      (Q := degreeStableMapProperty V' n γ) (R := degreeStableMapProperty V n β)
      (S := St[(stableMapDMRealization V n β).X]) (X := St[(stableMapDMRealization V' n γ).X])
      (b := degreeAsSlice V n β (𝟙 _)) (G := degreeAsSlice V' n γ (𝟙 _))
      (Φ := Φ) i p' hu m c g (degreeAsSlice V n β g) (degreeAsSlice_unit V n β g).some hg t et
  · intro l e
    unfold degreeMapComparison at hg ⊢
    exact ((MarkedFamilyComparison.iso_iff (degreeStableMapProperty V n β) m
      (degreeAsSlice V n β l) (degreeAsSlice V n β g)).mpr
        (degreeAsSlice_iso V n β l g e)).comp hg (Category.comp_id _)

/-- The map of a fixed degree into the larger target lifts over the smaller
base, preserving its marked family and the evaluation product. -/
@[blueprint "HodgeAtoms.Stack.stableMapDegreePiece"]
theorem stableMapDegreePiece {B B' : Scheme.{0}} (i : B' ⟶ B)
    (V V' : SmoothProjectiveComplexVariety)
    (p : V.scheme ⟶ B) (p' : V'.scheme ⟶ B')
    (j : V'.over ⟶ V.over) [AlgebraicGeometry.IsClosedImmersion j.left]
    (hu : j.left ≫ p = p' ≫ i) (n : ℕ) (m : Fin n)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (γ : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (e : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) γ = β)
    (W : StackOver SC)
    (f : St[W.X] ⟶ St[(stableMapDMRealization V n β).X])
    (ff : ∀ T, (f.app T).toFunctor.Faithful)
    (t : St[(stableMapDMRealization V n β).X] ⟶ St[schemeStack B])
    (Φ : St[(stableMapDMRealization V n β).X] ⟶ sliceExtension (stableMapSlicePseudofunctor p n))
    (et : Φ ≫ sliceToBase (stableMapSlicePseudofunctor p n) ≅ t)
    (c : MarkedFamilyComparison (X := St[(stableMapDMRealization V n β).X]) (stableMapObjectProperty p n) (degreeStableMapProperty V n β)
      Φ (degreeAsSlice V n β (𝟙 _)) (𝟙 _))
    (lift : ∀ (N : StackOver SC) (k : StackOver.Hom N (stableMapDMRealization V n β)),
      (∀ (T : Scheme.{0}) (x : St[N.X].obj ⟨op T⟩),
        ((schemeStackMap i).app ⟨op T⟩).toFunctor.essImage
          ((t.app ⟨op T⟩).toFunctor.obj ((k.left.app ⟨op T⟩).toFunctor.obj x))) →
      ∃ h : StackOver.Hom N W, Nonempty (((show St[N.X] ⟶ St[W.X] from h.left) ≫ f) ≅
        (show St[N.X] ⟶ St[(stableMapDMRealization V n β).X] from k.left))) :
    let N := stableMapDMRealization V' n γ
    let J : schemePower V'.over n ⟶ schemePower V.over n :=
      schemePowerLift V.over n (fun k => (Over.homMk
        (WidePullback.π (fun _ : Fin n => V'.over.hom) k)
        (WidePullback.π_arrow (fun _ : Fin n => V'.over.hom) k) : schemePower V'.over n ⟶ V'.over) ≫ j)
    ∃ h : StackOver.Hom N W,
      (∀ T, (h.left.app T).toFunctor.Full ∧ (h.left.app T).toFunctor.Faithful) ∧
      degreeMapComparison V V' j n β γ ((show St[N.X] ⟶ St[W.X] from h.left) ≫ f) ∧
      Nonempty ((((show St[N.X] ⟶ St[W.X] from h.left) ≫ f) ≫
        (show St[(stableMapDMRealization V n β).X] ⟶ St[schemeStack (schemePower V.over n).left] from
          (evaluationProductMorphism V n β).left)) ≅
        ((show St[N.X] ⟶ St[schemeStack (schemePower V'.over n).left] from
            (evaluationProductMorphism V' n γ).left) ≫
          (show St[schemeStack (schemePower V'.over n).left] ⟶ St[schemeStack (schemePower V.over n).left]
            from schemeStackMap J.left))) := by
  intro N J
  have key := stableMapClosedTargetMap V V' j n β γ e
  let k := key.choose
  have ffk := key.choose_spec.1
  have hk := key.choose_spec.2
  have aux := stableMapBaseTest i V V' p p' j hu n m β γ t Φ et c k.left hk
  exact liftStackMapWithEvaluation (N := N) (W := W) (M := stableMapDMRealization V n β)
    (Y := St[schemeStack (schemePower V.over n).left]) f k.left ff ffk
    (degreeMapComparison V V' j n β γ) aux.2 (evaluationProductMorphism V n β).left
    ((show St[N.X] ⟶ St[schemeStack (schemePower V'.over n).left] from
      (evaluationProductMorphism V' n γ).left) ≫ schemeStackMap J.left)
    (markedFamilyEvaluationProduct V V' j n m β γ k hk) (lift N k aux.1)

end HodgeAtoms.Stack
