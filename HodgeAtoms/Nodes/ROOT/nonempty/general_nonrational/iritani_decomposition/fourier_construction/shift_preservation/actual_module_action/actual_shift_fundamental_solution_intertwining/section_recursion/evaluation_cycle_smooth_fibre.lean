module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass.pushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_class_smooth_fibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.chow_pushforward_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.euler_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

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
/-- The rational homology class of a rational Chow class of the stack of a projective scheme. -/
local notation "cl(" P "," k "," z ")" => projectiveCycleClass P (k : ℤ)
  (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ (Comma.left P) (k : ℤ)).toIntLinearMap z)
local notation "part(" X "," k "," x ")" => DirectSum.component ℚ ℕ
  (fun r => ↥((TopCat.of (ComplexPoint X)).singularCohomology
    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) k x

/-- The cycle class carries the pushforward along a morphism of projective schemes to the pushforward in
homology. -/
theorem projectiveCycleClass_schemeStack_pushforward (P P' : Over S)
    [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left] [IsProjective P.hom]
    [hP : LocallyOfFiniteType (P.left ↘ S)]
    [AlgebraicGeometry.IsIntegral P'.left] [IsLocallyNoetherian P'.left] [IsProjective P'.hom]
    [hP' : LocallyOfFiniteType (P'.left ↘ S)]
    (c : P' ⟶ P) (h' : IsSeparatedDMFiniteType st(P')) (h : IsSeparatedDMFiniteType st(P))
    (cS : StackOver.Hom st(P') st(P)) (hc : cS.left = schemeStackMap c.left)
    (hp : IsProperMorphismDMStacks h' h cS) (d : ℕ)
    (z : rationalChowGroup (StackOver.X st(P')) (d : ℤ)) :
    cl(P, d, (chowProperPushforward ℂ (d : ℤ) h' h cS hp z)) =
      homologyMap ℚ (2 * d) (complexAnalytification.map c) cl(P', d, z) := by
  have : LocallyOfFiniteType P.hom := hP
  have : LocallyOfFiniteType P'.hom := hP'
  have : IsProper c.left := by
    have : IsProper (c.left ≫ P.hom) := by rw [Over.w c]; infer_instance
    exact IsProper.of_comp c.left P.hom
  have h := chowGroupSchemeStackHom_properPushforward ℂ P' P c (d : ℤ) h' h cS hc hp z
  exact (congrArg (projectiveCycleClass P (d : ℤ)) h).trans
    (projectiveCycleClass_proper_pushforward P' P c d _)

/-- The pairing of a component of a pulled back class with a homology class. -/
theorem mixedKroneckerPairing_pullback {X Z : TopCat.{0}} (c : X ⟶ Z) (r : ℕ)
    (w₀ : OrdinaryCohomologyRing Z ℚ) (z : Homology ℚ X r) :
    mixedKroneckerPairing ℚ X r (DirectSum.component ℚ ℕ
        (fun q => ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)) r
        (ordinaryCohomologyPullback ℚ c.hom w₀)) z =
      mixedKroneckerPairing ℚ Z r (DirectSum.component ℚ ℕ
        (fun q => ↥(Z.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)) r w₀)
        (homologyMap ℚ r c z) := by
  refine Eq.trans ?_ (mixedKroneckerPairing_naturality ℚ c r _ z)
  refine congrArg (fun x => mixedKroneckerPairing ℚ X r x z) ?_
  let pull : ∀ q : ℕ, ↥(Z.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q) →ₗ[ℚ]
      ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q) :=
    fun q => (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) c q).hom
  have hlin : (ordinaryCohomologyPullback ℚ c.hom).toLinearMap w₀ = DirectSum.lmap pull w₀ :=
    LinearMap.congr_fun (ordinaryCohomologyPullback_toLinearMap ℚ c) w₀
  change DirectSum.component ℚ ℕ _ r ((ordinaryCohomologyPullback ℚ c.hom).toLinearMap w₀) = _
  rw [hlin, ← DirectSum.apply_eq_component ℚ w₀ r,
    ← DirectSum.apply_eq_component ℚ (DirectSum.lmap pull w₀) r]
  exact DirectSum.lmap_apply pull w₀ r

/-- Let the preimage of a smooth divisor have the curve class `δ`, contracted to the divisor. The pairing of
the evaluation cycle of the total space with a product of the pulled back divisor class and `w₀` is the sum of
the pairings of the evaluation cycles of the preimage with the restriction of `w₀`. -/
@[blueprint "HodgeAtoms.evaluationCycleClass_smooth_fibre"]
theorem evaluationCycleClass_smooth_fibre (V V' Q D : SmoothProjectiveComplexVariety)
    (f : V.over ⟶ Q.over) [Smooth f.left] (j : V'.over ⟶ V.over) [IsClosedImmersion j.left]
    (g : V'.over ⟶ D.over) (i : D.over ⟶ Q.over) [IsClosedImmersion i.left]
    (cart : IsPullback j g f i)
    (dim : TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1)
    (hloc : IsEtaleLocallyProduct f.left Q.structureMap)
    (u : (TopCat.of (ComplexPoint Q.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (hu : ∀ y : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ,
      complexDescendantCorrelator Q 3 (fun _ => 0) 0 ![ch[Q] (DirectSum.of _ 2 u), y, 1] =
        complexDescendantCorrelator D 3 (fun _ => 0) 0
          ![ordinaryCohomologyPullback ℂ (complexAnalytification.map i).hom y, 1, 1])
    [IsProper g.left] (n : ℕ) (δ : effectiveNumericalCurveClasses V'.structureMap)
    (hδ : properNumericalCurvePushforward g.left (Over.w g) δ.val = 0)
    (huniq : ∀ δ', numericalInclusionPushforward j.left (Over.w j) δ' =
      numericalInclusionPushforward j.left (Over.w j) δ → δ' = δ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (hβ : β ∈ representedStableMapHomologyClasses V.over
      (numericalInclusionPushforward j.left (Over.w j) δ))
    (d : ℕ) (hd : Stack.gwVirtualDimension V (n + 1) β = ((d + 1 : ℕ) : ℤ))
    (w₀ : OrdinaryCohomologyRing (ComplexPoint (schemePower V.over (n + 1))) ℚ) :
    mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower V.over (n + 1)))) (2 * (d + 1))
        (DirectSum.component ℚ ℕ
          (fun r => ↥((TopCat.of (ComplexPoint (schemePower V.over (n + 1)))).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * (d + 1))
          (ordinaryCohomologyPullback ℚ (Stack.schemePowerProjTop V.over (n + 1) 0).hom
            (ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom (DirectSum.of _ 2 u)) * w₀))
        (Stack.evaluationCycleClass V (n + 1) β (d + 1)
          (Stack.virtualFundamentalClass V (n + 1) β ((d + 1 : ℕ) : ℤ))) =
      ∑ β' ∈ (representedStableMapHomologyClasses_finite V' δ).toFinset with
          IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β,
        mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower V'.over (n + 1)))) (2 * d)
          (DirectSum.component ℚ ℕ
            (fun r => ↥((TopCat.of (ComplexPoint (schemePower V'.over (n + 1)))).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * d)
            (ordinaryCohomologyPullback ℚ (complexAnalytification.map
              (schemePowerLift V.over (n + 1) (fun k => (Over.homMk
                (WidePullback.π (fun _ : Fin (n + 1) => V'.over.hom) k)
                (WidePullback.π_arrow (fun _ : Fin (n + 1) => V'.over.hom) k) :
                  schemePower V'.over (n + 1) ⟶ V'.over) ≫ j))).hom w₀))
          (Stack.evaluationCycleClass V' (n + 1) β' d
            (Stack.virtualFundamentalClass V' (n + 1) β' (d : ℤ))) := by
  classical
  let P := schemePower V.over (n + 1)
  let P' := schemePower V'.over (n + 1)
  obtain ⟨_, _, _, hPf, _, _⟩ := schemePower_projective_integral V (n + 1)
  obtain ⟨_, _, _, hPf', _, _⟩ := schemePower_projective_integral V' (n + 1)
  have : LocallyOfFiniteType (P.left ↘ S) := hPf
  have : LocallyOfFiniteType (P'.left ↘ S) := hPf'
  have : IsProper P.hom := inferInstance
  have : IsProper P'.hom := inferInstance
  have : Smooth P.hom := by
    obtain ⟨e, he⟩ := Smooth.exists_smoothOfRelativeDimension V.structureMap
    have : SmoothOfRelativeDimension e V.over.hom := he
    have := schemePower_smoothOfRelativeDimension V.over e (n + 1)
    exact SmoothOfRelativeDimension.smooth ((n + 1) * e) P.hom
  have hD : IsSeparatedDMFiniteType st(D.over) := schemeStackOver_dm_ft D.over
  have hQ : IsSeparatedDMFiniteType st(Q.over) := schemeStackOver_dm_ft Q.over
  have hP : IsSeparatedDMFiniteType st(P) := schemeStackOver_dm_ft P
  have hP' : IsSeparatedDMFiniteType st(P') := schemeStackOver_dm_ft P'
  have mapS : ∀ {X Y : Over S} (c : X ⟶ Y), ∃ cS : StackOver.Hom st(X) st(Y),
      cS.left = schemeStackMap c.left := fun {X Y} c =>
    ⟨StackOver.Hom.mk' (schemeStackMap c.left) (fun U y => by
      change _ ≫ c.left ≫ Y.hom = _ ≫ X.hom
      rw [Over.w c]), rfl⟩
  obtain ⟨iS, hiS⟩ := mapS i
  let r : P ⟶ Q.over := (Over.homMk
      (WidePullback.π (fun _ : Fin (n + 1) => V.over.hom) 0)
      (WidePullback.π_arrow (fun _ : Fin (n + 1) => V.over.hom) 0) :
        schemePower V.over (n + 1) ⟶ V.over) ≫ f
  obtain ⟨rS, hrS⟩ := mapS r
  let J : P' ⟶ P := schemePowerLift V.over (n + 1) (fun k => (Over.homMk
      (WidePullback.π (fun _ : Fin (n + 1) => V'.over.hom) k)
      (WidePullback.π_arrow (fun _ : Fin (n + 1) => V'.over.hom) k) :
        schemePower V'.over (n + 1) ⟶ V'.over) ≫ j)
  obtain ⟨JS, hJS⟩ := mapS J
  have hreg : IsStackRegularClosedImmersionOfCodimension 1 iS.left := by
    rw [hiS]
    exact schemeStackMap_divisor_regular Q D i dim
  obtain ⟨_, _, m1, m2, m3, m4⟩ := stableMapDMRealization_properties.{0} V (n + 1) β
  have hM : IsSeparatedDMFiniteType (stableMapDMRealization V (n + 1) β) := ⟨m2, m3, m1⟩
  have hM' : ∀ β', IsSeparatedDMFiniteType (stableMapDMRealization V' (n + 1) β') := fun β' => by
    obtain ⟨_, _, k1, k2, k3, _⟩ := stableMapDMRealization_properties.{0} V' (n + 1) β'
    exact ⟨k2, k3, k1⟩
  have pM' : ∀ β', dmFiniteTypeProperStacks.IsProperStack (stableMapDMRealization V' (n + 1) β') :=
    fun β' => (stableMapDMRealization_properties.{0} V' (n + 1) β').2.2.2.2.2
  let ev := evaluationProductMorphism V (n + 1) β
  have hev : IsProperMorphismDMStacks hM hP ev := properDMStack_hom_isProper hM hP m4 ev
  have hev' : ∀ β', IsProperMorphismDMStacks (hM' β') hP' (evaluationProductMorphism V' (n + 1) β') :=
    fun β' => properDMStack_hom_isProper (hM' β') hP' (pM' β') _
  have hJ : IsProperMorphismDMStacks hP' hP JS :=
    properDMStack_hom_isProper hP' hP (schemeStackOver_isProper P') JS
  let t : StackOver.Hom (stableMapDMRealization V (n + 1) β) st(Q.over) :=
    (show (stableMapDMRealization V (n + 1) β).toOver ⟶ (StackOver.toOver st(Q.over)) from ev ≫ rS)
  have hW := twoFibreProduct_dmFiniteType hD hQ hP iS rS
  have hW₁ := twoFibreProduct_dmFiniteType hD hQ hM iS t
  have hp : IsProperMorphismDMStacks hW hP (StackOver.twoFibreProductFst rS iS) :=
    isProperMorphismDMStacks_of_isClosedImmersion hW hP _
      (isClosedImmersion_twoFibreProductFst iS rS
        ((isStackRegularClosedImmersionOfCodimension_iff _ _).mp hreg).1)
  have hp₁ : IsProperMorphismDMStacks hW₁ hM (StackOver.twoFibreProductFst t iS) :=
    isProperMorphismDMStacks_of_isClosedImmersion hW₁ hM _
      (isClosedImmersion_twoFibreProductFst iS t
        ((isStackRegularClosedImmersionOfCodimension_iff _ _).mp hreg).1)
  have hd' : ((d + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (d : ℤ) := by push_cast; omega
  obtain ⟨h, hev_h, hsum⟩ := virtualFundamentalClass_smooth_fibre V V' Q D f j g i cart dim hloc n δ hδ
    huniq β hβ d hd hD hQ iS hiS hreg rS hrS hM hd'
  have hh : ∀ β' hβ', IsProperMorphismDMStacks (hM' β') hW₁ (h β' hβ') := fun β' hβ' =>
    properDMStack_hom_isProper (hM' β') hW₁ (pM' β') _
  have hsum := hsum hW₁ hM' hh
  obtain ⟨q, hq, hsq, hgysin⟩ := refinedGysin_proper hD hQ hP hM iS rS 1 hreg ev hev ((d + 1 : ℕ) : ℤ)
  let x := Stack.virtualFundamentalClass V (n + 1) β ((d + 1 : ℕ) : ℤ)
  let x' := fun β' => Stack.virtualFundamentalClass V' (n + 1) β' (d : ℤ)
  let Fs := (representedStableMapHomologyClasses_finite V' δ).toFinset.filter
    (fun β' => IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β)
  -- the intersection of the evaluation cycle with the divisor
  have cut : chowProperPushforward ℂ (d : ℤ) hW hP (StackOver.twoFibreProductFst rS iS) hp
      (rationalChowReindex hd' (refinedGysin hD hQ hP iS rS 1 hreg ((d + 1 : ℕ) : ℤ)
        (chowProperPushforward ℂ ((d + 1 : ℕ) : ℤ) hM hP ev hev x))) =
      ∑ y ∈ Fs.attach, chowProperPushforward ℂ (d : ℤ) hP' hP JS hJ
        (chowProperPushforward ℂ (d : ℤ) (hM' y.1) hP' (evaluationProductMorphism V' (n + 1) y.1)
          (hev' y.1) (x' y.1)) := by
    have e1 := LinearMap.congr_fun hgysin x
    simp only [LinearMap.comp_apply] at e1
    rw [e1, ← chowProperPushforward_reindex]
    have e2 := LinearMap.congr_fun (chowProperPushforward_square_of_iso hW₁ hW hM hP q
      (StackOver.twoFibreProductFst rS iS) (StackOver.twoFibreProductFst t iS) ev hq hp hp₁ hev
      hsq.twoCell (d : ℤ)) (rationalChowReindex hd'
        (refinedGysin hD hQ hM iS t 1 hreg ((d + 1 : ℕ) : ℤ) x))
    simp only [LinearMap.comp_apply] at e2
    refine e2.trans ?_
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    let hy := (Finset.mem_filter.mp y.2).2
    have hk := dmStackProperComposition (hM' y.1) hW₁ hM (h y.1 hy)
      (StackOver.twoFibreProductFst t iS) (hh y.1 hy) hp₁
    have e3 := LinearMap.congr_fun (chowProperPushforward_comp ℂ (d : ℤ) (hM' y.1) hW₁ hM (h y.1 hy)
      (StackOver.twoFibreProductFst t iS) (hh y.1 hy) hp₁).2 (x' y.1)
    have e4 := LinearMap.congr_fun (chowProperPushforward_square_of_iso (hM' y.1) hM hP' hP
      (show (stableMapDMRealization V' (n + 1) y.1).toOver ⟶
        (stableMapDMRealization V (n + 1) β).toOver from
          h y.1 hy ≫ StackOver.twoFibreProductFst t iS)
      ev (evaluationProductMorphism V' (n + 1) y.1) JS hk hev (hev' y.1) hJ
      (by rw [hJS]; exact hev_h y.1 hy) (d : ℤ)) (x' y.1)
    simp only [LinearMap.comp_apply] at e3 e4
    exact (congrArg _ e3).symm.trans e4
  have pull : ordinaryCohomologyPullback ℚ (Stack.schemePowerProjTop V.over (n + 1) 0).hom
      (ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom (DirectSum.of _ 2 u)) =
      ordinaryCohomologyPullback ℚ (complexAnalytification.map r).hom (DirectSum.of _ 2 u) := by
    refine (ordinaryCohomologyPullback_comp_ℚ _ _ _).symm.trans ?_
    exact congrArg (fun m : TopCat.of (ComplexPoint P) ⟶ TopCat.of (ComplexPoint Q.over) =>
      ordinaryCohomologyPullback ℚ m.hom (DirectSum.of _ 2 u))
      (complexAnalytification.map_comp (Over.homMk
      (WidePullback.π (fun _ : Fin (n + 1) => V.over.hom) 0)
      (WidePullback.π_arrow (fun _ : Fin (n + 1) => V.over.hom) 0) :
        schemePower V.over (n + 1) ⟶ V.over) f).symm
  rw [pull, evaluationCycleClass_eq_pushforward V (n + 1) β (d + 1) x hM hP hev]
  refine (projectiveCycleClass_refinedGysin_divisor Q D i dim u hu P r hD hQ hP iS hiS rS hrS hreg
    hW hp d hd' _ w₀).trans ?_
  rw [cut, map_sum, map_sum, map_sum]
  refine Eq.trans ?_ (Finset.sum_attach Fs _)
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [evaluationCycleClass_eq_pushforward V' (n + 1) y.1 d (x' y.1) (hM' y.1) hP' (hev' y.1)]
  rw [projectiveCycleClass_schemeStack_pushforward P P' J hP' hP JS hJS hJ d]
  exact (mixedKroneckerPairing_pullback (complexAnalytification.map J) (2 * d) w₀ _).symm

end HodgeAtoms
