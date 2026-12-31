module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.morphism_properties
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack_of_representable

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- If a morphism between the extensions of two stacks over a slice is representable by algebraic
spaces and the target stack is algebraic, then the source stack is algebraic. -/
private theorem isAlgebraicStack_ofSlice_of_representable {S : Scheme.{0}}
    (F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hFG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hGG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨T⟩))
    (hGS : G.IsStack (Scheme.fppfTopology.over S))
    (Q : BaseHomProperty.{0})
    (q : sliceExtension F ⟶ sliceExtension G) (hq : IsRepresentableWith Q q)
    (hG : IsAlgebraicStack (StackOver.ofSlice G hGG hGS).X) :
    IsAlgebraicStack (StackOver.ofSlice F hFG hFS).X :=
  isAlgebraicStack_of_representable (X := (StackOver.ofSlice F hFG hFS).X)
    (Y := (StackOver.ofSlice G hGG hGS).X) q
    ⟨hq.1, hq.2.1, fun T t => (hq.2.2 T t).imp fun _ _ => trivial⟩ hG

@[blueprint "stable_map_square_geometry_stack_properties"]
theorem stableMapSquare_geometry_stackProperties
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let B₀ := prestableCurveStack n S
    let C₀ := (universalPrestableCurve.{0} n).over S
    let q₀ := (universalPrestableCurve.{0} n).projectionOver S
    let pLarge := degreeForgetfulMorphism Y n β
    let M := (stableMapDMRealization Y n β).X
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    let Cabs : SchPseudofunctor.{0} := sliceExtension C₀
    ∀ (p₀ : M₀ ⟶ B₀)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge)
      (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
      (hBS : B₀.IsStack (Scheme.fppfTopology.over S))
      (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩))
      (hCS : C₀.IsStack (Scheme.fppfTopology.over S)),
      let B := (StackOver.ofSlice B₀ hBG hBS).X
      let C' := (StackOver.ofSlice C₀ hCG hCS).X
      ∀ (iM : M₀ ⟶ abs.comp Mabs)
        (iB : B₀ ⟶ abs.comp Babs)
        (iC : C₀ ⟶ abs.comp Cabs)
        (p : Mabs ⟶ Babs)
        (q : Cabs ⟶ Babs)
        (bCurve : Babs ⟶ markedCurveStack n)
        (ib : iB ≫ abs.whiskerLeft bCurve ≅ 𝟙 B₀)
        (ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
        (_iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
        IsSliceInclusion.{1, 0, 0, 1} M₀ iM →
        IsSliceInclusion.{1, 0, 0, 1} B₀ iB →
        IsSliceInclusion.{1, 0, 0, 1} C₀ iC →
      IsDeligneMumford M ∧ IsAlgebraicStack B ∧ IsAlgebraicStack C' := by
  intro S M₀ B₀ C₀ q₀ pLarge M abs Mabs Babs Cabs p₀ mp hBG hBS hCG hCS B C' iM iB iC
    p q bCurve ib ip iq hM hB hC
  obtain ⟨-, -, -, hDM, -, -⟩ := stableMapDMRealization_properties.{0} Y n β
  obtain ⟨hG', hS', hAlg, -⟩ := diagonalAndMarkedAtlas (Spec (.of ℂ)) n
  -- `C'` is algebraic because its map to `B` is representable by algebraic spaces.
  have hq := (stableMapSquare_geometry_morphismProperties Y n β p₀ mp hBG hBS hCG hCS
    iM iB iC p q bCurve ib ip iq hM hB hC).2.2
  exact ⟨hDM, hAlg, isAlgebraicStack_ofSlice_of_representable C₀ B₀ hCG hCS hBG hBS _ q hq hAlg⟩

end HodgeAtoms.Stack
