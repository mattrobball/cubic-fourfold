module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.smooth_fibre_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "ch[" Y "]" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y))))

local notation "st(" X ")" =>
  (⟨schemeStack (Comma.left X), schemeStackMap (Comma.hom X)⟩ : StackOver (Spec (CommRingCat.of ℂ)))

/-- Let the preimage of a smooth divisor have the curve class `δ`, contracted to the divisor. The intersection
of the virtual class of the stable maps to the total space with the divisor is the sum of the virtual classes
of the stable maps to the preimage, over the homology classes with the given pushforward. -/
@[blueprint "HodgeAtoms.virtualFundamentalClass_smooth_fibre"]
theorem virtualFundamentalClass_smooth_fibre (V V' Q D : SmoothProjectiveComplexVariety)
    (f : V.over ⟶ Q.over) [Smooth f.left] (j : V'.over ⟶ V.over) [IsClosedImmersion j.left]
    (g : V'.over ⟶ D.over) (i : D.over ⟶ Q.over) [IsClosedImmersion i.left]
    (cart : IsPullback j g f i)
    (dim : TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1)
    (hloc : IsEtaleLocallyProduct f.left Q.structureMap)
    [IsProper g.left] (n : ℕ) (δ : effectiveNumericalCurveClasses V'.structureMap)
    (hδ : properNumericalCurvePushforward g.left (Over.w g) δ.val = 0)
    (huniq : ∀ δ', numericalInclusionPushforward j.left (Over.w j) δ' =
      numericalInclusionPushforward j.left (Over.w j) δ → δ' = δ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (hβ : β ∈ representedStableMapHomologyClasses V.over
      (numericalInclusionPushforward j.left (Over.w j) δ))
    (d : ℕ) (hd : Stack.gwVirtualDimension V (n + 1) β = ((d + 1 : ℕ) : ℤ))
    (hD : IsSeparatedDMFiniteType st(D.over)) (hQ : IsSeparatedDMFiniteType st(Q.over))
    (iS : StackOver.Hom st(D.over) st(Q.over)) (hiS : iS.left = schemeStackMap i.left)
    (hreg : IsStackRegularClosedImmersionOfCodimension 1 iS.left)
    (rS : StackOver.Hom st((schemePower V.over (n + 1))) st(Q.over))
    (hrS : rS.left = schemeStackMap ((Over.homMk
      (WidePullback.π (fun _ : Fin (n + 1) => V.over.hom) 0)
      (WidePullback.π_arrow (fun _ : Fin (n + 1) => V.over.hom) 0) :
        schemePower V.over (n + 1) ⟶ V.over) ≫ f).left)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization V (n + 1) β))
    (hd' : ((d + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (d : ℤ)) :
    let ev := evaluationProductMorphism V (n + 1) β
    let t : StackOver.Hom (stableMapDMRealization V (n + 1) β) st(Q.over) :=
      (show (stableMapDMRealization V (n + 1) β).toOver ⟶ (StackOver.toOver st(Q.over)) from ev ≫ rS)
    let W := StackOver.twoFibreProduct t iS
    let J : schemePower V'.over (n + 1) ⟶ schemePower V.over (n + 1) :=
      schemePowerLift V.over (n + 1) (fun k => (Over.homMk
      (WidePullback.π (fun _ : Fin (n + 1) => V'.over.hom) k)
      (WidePullback.π_arrow (fun _ : Fin (n + 1) => V'.over.hom) k) :
        schemePower V'.over (n + 1) ⟶ V'.over) ≫ j)
    ∃ h : ∀ β' : IntegralSingularHomology 2 (ComplexPoint V'.over),
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β →
          StackOver.Hom (stableMapDMRealization V' (n + 1) β') W,
      (∀ β' hβ', Nonempty
        ((((show (stableMapDMRealization V' (n + 1) β').X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor
              from (h β' hβ').left) ≫
            (show W.X.toSchPseudofunctor ⟶ (stableMapDMRealization V (n + 1) β).X.toSchPseudofunctor
              from (StackOver.twoFibreProductFst t iS).left)) ≫
          (show (stableMapDMRealization V (n + 1) β).X.toSchPseudofunctor ⟶
              (schemeStack (schemePower V.over (n + 1)).left).toSchPseudofunctor from ev.left)) ≅
        ((show (stableMapDMRealization V' (n + 1) β').X.toSchPseudofunctor ⟶
              (schemeStack (schemePower V'.over (n + 1)).left).toSchPseudofunctor
              from (evaluationProductMorphism V' (n + 1) β').left) ≫
          (show (schemeStack (schemePower V'.over (n + 1)).left).toSchPseudofunctor ⟶
              (schemeStack (schemePower V.over (n + 1)).left).toSchPseudofunctor
              from schemeStackMap J.left)))) ∧
      ∀ (hW : IsSeparatedDMFiniteType W)
        (hM' : ∀ β', IsSeparatedDMFiniteType (stableMapDMRealization V' (n + 1) β'))
        (hh : ∀ β' hβ', IsProperMorphismDMStacks (hM' β') hW (h β' hβ')),
        rationalChowReindex hd' (refinedGysin hD hQ hM iS t 1 hreg ((d + 1 : ℕ) : ℤ)
            (Stack.virtualFundamentalClass V (n + 1) β ((d + 1 : ℕ) : ℤ))) =
          ∑ x ∈ ((representedStableMapHomologyClasses_finite V' δ).toFinset.filter (fun β' =>
              IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β)).attach,
            chowProperPushforward ℂ (d : ℤ) (hM' x.1) hW
              (h x.1 (Finset.mem_filter.mp x.2).2) (hh x.1 (Finset.mem_filter.mp x.2).2)
              (Stack.virtualFundamentalClass V' (n + 1) x.1 (d : ℤ)) := by
  have hdim : ∀ β' ∈ representedStableMapHomologyClasses V'.over δ,
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β →
        Stack.gwVirtualDimension V' (n + 1) β' = (d : ℤ) := by
    intro β' hβ' h
    have h' := gwVirtualDimension_smooth_fibre V V' Q D f j g i cart dim (n + 1) δ hδ β' hβ'
    rw [h, hd] at h'
    push_cast at h'
    omega
  obtain ⟨dV, hdV⟩ := Smooth.exists_smoothOfRelativeDimension V.structureMap
  obtain ⟨dV', hdV'⟩ := Smooth.exists_smoothOfRelativeDimension V'.structureMap
  obtain ⟨q, hq⟩ := Smooth.exists_smoothOfRelativeDimension Q.structureMap
  obtain ⟨s, hs⟩ := Smooth.exists_smoothOfRelativeDimension D.structureMap
  obtain rfl : q = s + 1 :=
    (SmoothOfRelativeDimension.dim_eq (f := Q.structureMap) q).symm.trans
      (dim.trans (congrArg (· + 1) (SmoothOfRelativeDimension.dim_eq (f := D.structureMap) s)))
  have sq := cart.map (Over.forget _)
  have hQs : SmoothAlgebraicStackOfDimension st(Q.over) ((s + 1 : ℕ) : ℤ) :=
    ⟨(schemeStack_isDeligneMumford _).isAlgebraicStack, schemeStack_smoothOver _ Q.smooth,
      smoothSchemeStack_hasDimensionAt (d := s + 1) _ hq⟩
  have hDs : SmoothAlgebraicStackOfDimension st(D.over) (s : ℤ) :=
    ⟨(schemeStack_isDeligneMumford _).isAlgebraicStack, schemeStack_smoothOver _ D.smooth,
      smoothSchemeStack_hasDimensionAt (d := s) _ hs⟩
  have hg : Smooth g.left := MorphismProperty.of_isPullback sq (inferInstanceAs (Smooth f.left))
  have hf : IsProper f.left := by
    have : IsProper (f.left ≫ Q.structureMap) := by
      rw [show f.left ≫ Q.structureMap = V.structureMap from Over.w f]
      infer_instance
    exact IsProper.of_comp f.left Q.structureMap
  have hwf : f.left ≫ Q.structureMap = V.structureMap := Over.w f
  have hwg : g.left ≫ D.structureMap = V'.structureMap := Over.w g
  have hci : AlgebraicGeometry.IsClosedImmersion i.left := inferInstance
  obtain ⟨B', b₀'⟩ := D
  obtain ⟨i₀, hi₀, rfl⟩ : ∃ (i₀ : B' ⟶ Q.scheme) (h : i₀ ≫ Q.structureMap = b₀'),
      i = Over.homMk i₀ h := ⟨i.left, Over.w i, rfl⟩
  have : AlgebraicGeometry.IsClosedImmersion i₀ := hci
  subst hi₀
  exact Stack.refinedGysin_virtualClass_baseChange Q.structureMap i₀ s hQs hDs V V' f.left hwf g.left hwg j.left sq
    hloc j rfl (n + 1) 0 δ hδ huniq β hβ hQ hD hM iS hiS hreg _
    ⟨eqToIso (congrArg (fun m => (evaluationProductMorphism _ (n + 1) β).left ≫ m) hrS)⟩
    _ _ hd hd' hdim

end HodgeAtoms
