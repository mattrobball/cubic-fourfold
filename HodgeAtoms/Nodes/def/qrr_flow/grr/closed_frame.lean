module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.frame_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_frame_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.frame_connected
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».stack_empty_fibre_contractible
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.AlgebraicGeometry.Group.Cartier

import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.parameter_presentation
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.quotient_spans
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.connected_descent
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms
open Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The presentation of a stack by a quotient gives compatible spans from flat covers with geometrically connected fibres. -/
theorem qrrClosedFrame {S : Scheme.{0}} {P : StackInGroupoids.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (H W : Over S) [GrpObj H] [ModObj H W] [Smooth H.hom] [GeometricallyConnected H.hom]
    (θ : F ⟶ quotientSlice H W) (hθ : ∀ V : Over S, (θ.app ⟨op V⟩).toFunctor.IsEquivalence)
    (U : Over S) (p : StackInGroupoids.Hom P (StackOver.ofSlice F hG hS).X)
    (b : StackInGroupoids.Hom P (schemeStack U.left))
    (e : (p ≫ (StackOver.ofSlice F hG hS).toBase :
        P.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ b ≫ schemeStackMap U.hom)
    (sq : IsTwoCartesianWithCell (StackOver.ofSlice F hG hS).toBase (schemeStackMap U.hom) p b e) :
    let C := P.toSchPseudofunctor.CoGrothendieck
    ∃ (a : C) (d : C → C) (q : ∀ x, d x ⟶ x) (t : ∀ x, d x ⟶ a),
      (∀ {x y} (f : x ⟶ y), ∃ m : d x ⟶ d y, m ≫ q y = q x ≫ f ∧ m ≫ t y = t x) ∧
      ∀ x, GeometricallyConnected (q x).base ∧ Flat (q x).base ∧ LocallyOfFinitePresentation (q x).base := by
  let M := StackOver.ofSlice F hG hS
  let Q := quotientSlice H W
  let J : M.X.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck :=
    sliceExtensionTotalComparison F ⋙ map θ
  have := sliceExtensionTotalComparison_isEquivalence F
  have := coGrothendieckMap_isEquivalence θ (fun V => hθ V.as.unop)
  have : J.IsEquivalence := inferInstanceAs
    (sliceExtensionTotalComparison F ⋙ map θ).IsEquivalence
  let α : J ⋙ forget Q ⋙ Over.forget S ≅ forget M.X.toSchPseudofunctor :=
    sliceExtensionTotalComparisonProjection F
  have hα (x : M.X.toSchPseudofunctor.CoGrothendieck) :
      α.hom.app x ≫ M.str x.fiber = (J.obj x).base.hom := by
    rcases x with ⟨V, ⟨y, hy⟩⟩
    change y.base.left = V at hy
    subst V
    exact Category.id_comp y.base.hom
  obtain ⟨p₀, r, hp, _, lift⟩ := quotientSlice_frame_spans H W
  obtain ⟨a, d, q, t, hq, hl⟩ := stack_product_spans U p b e sq J α hα _ _ p₀ r lift
  refine ⟨a,d,q,t,hl,?_⟩
  intro x
  let y := J.obj ((map p).obj x)
  let X : QuotientStackObj H W y.base := y.fiber
  let := X.act
  have : IsFppfGTorsor (G := H) X.π := X.isTorsor
  have hi : Nonempty (Arrow.mk (p₀ y).base.left ≅ Arrow.mk (q x).base) := hq x
  rw [hp y] at hi
  obtain ⟨i⟩ := hi
  exact ⟨(MorphismProperty.arrow_mk_iso_iff (@GeometricallyConnected) i).mp
    (IsFppfGTorsor.geometricallyConnected (G := H) X.π),
    (MorphismProperty.arrow_mk_iso_iff (@Flat) i).mp X.isTorsor.isFlat,
    (MorphismProperty.arrow_mk_iso_iff (@LocallyOfFinitePresentation) i).mp
      X.isTorsor.locallyOfFinitePresentation⟩

/-- A stable map stack is empty on nonempty schemes or admits compatible spans from connected flat covers. -/
theorem qrrStableSpans (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let P := (stableMapDMRealization Y n β).X
    (∀ x : P.toSchPseudofunctor.CoGrothendieck, IsEmpty x.base) ∨
    (let C := P.toSchPseudofunctor.CoGrothendieck
    ∃ (a : C) (d : C → C) (q : ∀ x, d x ⟶ x) (t : ∀ x, d x ⟶ a),
      (∀ {x y} (f : x ⟶ y), ∃ m : d x ⟶ d y, m ≫ q y = q x ≫ f ∧ m ≫ t y = t x) ∧
      ∀ x, GeometricallyConnected (q x).base ∧ Flat (q x).base ∧ LocallyOfFinitePresentation (q x).base) := by
  intro P
  let p := 𝟙 P.toSchPseudofunctor
  let v := (stableMapDMRealization Y n β).toBase
  have unit : ∃ e : (p ≫ v : P.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor) ≅
      v ≫ schemeStackMap (𝟙 Base), IsTwoCartesianWithCell v (schemeStackMap (𝟙 Base)) p v e := by
    rw [Stack.schemeStackMap_id_eq]
    exact ⟨_, isTwoCartesianWithCell_identity v⟩
  obtain ⟨e,sq⟩ := unit
  obtain ⟨pres⟩ := Y.projective.nonempty_presentation
  let N := pres.ambientDimension
  let j : Y.over ⟶ (standardProjectiveO1 N).1 :=
    Over.homMk (pres.immersion ≫ (standardProjectiveComparison N).inv) (by
      rw [Category.assoc, standardProjectiveComparison_inv_toBase]
      exact pres.immersion_toBase)
  have : _root_.AlgebraicGeometry.IsClosedImmersion pres.immersion := pres.isClosedImmersion
  have : _root_.AlgebraicGeometry.IsClosedImmersion j.left := inferInstanceAs
    (_root_.AlgebraicGeometry.IsClosedImmersion (pres.immersion ≫ (standardProjectiveComparison N).inv))
  let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
  let := ComplexPoint.secondCountableTopology Y.over
  let Ttop := TopCat.of (ComplexPoint Y.over)
  let d : ℤ := ((Ttop.singularKronecker ℤ 2
    ((cochainModelComparison ℤ Ttop 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
    (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
  have hG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β
  have hS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β
  by_cases hempty : d < 0 ∨ d = 0 ∧ n ≤ 2
  · have h := (HilbertGraph.homologicalDegreeComponent_emptyCase.{0} Y n β hG hS N j hempty).1
    have empty (x : P.toSchPseudofunctor.CoGrothendieck) : IsEmpty x.base := by
      let z := ((map p).obj x).fiber
      have he : z.1.base.left = x.base := z.2
      rw [← he]
      exact ⟨fun t => (h z.1.base ⟨t⟩).false z.1.fiber⟩
    exact Or.inl empty
  have hdeg : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hstable : 3 ≤ 3 * d.toNat + n := by omega
  obtain ⟨_, _, _, _, act, _, _, _, _, _, _, _, a, _, θ, hθ, _⟩ :=
    HilbertGraph.homologicalDegreeComponent_frameCase.{0} Y n β N j d.toNat hdeg hstable
  have := generalLinear_geometricallyConnected ℂ (3 * d.toNat + n - 1)
  have : Smooth (TauCeti.GeneralLinear.groupScheme ℂ (3 * d.toNat + n - 1)).X.hom :=
    TauCeti.AlgebraicGeometry.smooth_of_grpObj_of_charZero
      (TauCeti.GeneralLinear.groupScheme ℂ (3 * d.toNat + n - 1)).X

  exact Or.inr (qrrClosedFrame hG hS _ _ θ hθ (Over.mk (𝟙 Base)) p v e sq)

end HodgeAtoms
