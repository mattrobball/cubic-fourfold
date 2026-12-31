module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.pulled_back_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.vertical_weights
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.point_continuous_map_comp
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.numerical_curve_map_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.ordinary_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.def.chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.def.chow.proper_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_degree_normalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_hodge_riemann
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
public import HodgeAtoms.Nodes.def.iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.kronecker_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
public import HodgeAtoms.Nodes.def.chow.proper_pushforward_public.map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api
public import TauCeti.AlgebraicGeometry.Chow.DivisorClass
public import TauCeti.AlgebraicGeometry.Curves.Smooth

import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry MonObj DirectSum TensorProduct BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "HT" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The inclusion of one-cycles (viewed as cycles of dimension one) into the cycle class map. -/
noncomputable abbrev curveCycleIncl (X : SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.IsLocallyNoetherian X.over.left] :
    oneCycleGroup X.over.left ≤ TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.over.left 1 :=
  fun _ hZ => TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mpr
    (fun x hx => TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr
      ⟨1, hZ x hx, rfl⟩)

/-- One-cycles to the Chow group of curves of `X`, as the statement of the node does it. -/
noncomputable abbrev curveChowClass (X : SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.IsLocallyNoetherian X.over.left] :
    oneCycleGroup X.over.left →+ TauCeti.AlgebraicGeometry.Chow.ChowGroup X.over.left 1 :=
  (TauCeti.AlgebraicGeometry.Chow.cycleClass (X := X.over.left) (k := 1)).comp
    (AddSubgroup.inclusion (curveCycleIncl X))

/-- The coefficient change of the statement of the node: `a ↦ 1 ⊗ₜ a` from Chow groups to
`ℚ`-coefficients. -/
noncomputable abbrev curveRatClass (X : SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.IsLocallyNoetherian X.over.left] :
    TauCeti.AlgebraicGeometry.Chow.ChowGroup X.over.left 1 →+
      TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.over.left 1) :=
  (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom

/-- The cycle class of a one-cycle, as the statement of the node does it. -/
noncomputable abbrev curveCycleClass (X : SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.IsLocallyNoetherian X.over.left]
    [AlgebraicGeometry.LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ))]
    (β : oneCycleGroup X.over.left) :
    AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint X.over)) (2 * 1) :=
  (projectiveCycleClass X.over 1).toAddMonoidHom (curveRatClass X (curveChowClass X β))

/-- On a smooth connected 1-dimensional integral projective scheme, the fundamental cycle of the
stable-map image cycle is the underlying cycle of the closed-subscheme cycle of the identity. -/
theorem fundamentalCycle_eq_closedSubschemeCycle_one
    (C : Over Base) [AlgebraicGeometry.IsIntegral C.left]
    [LocallyOfFiniteType (C.left ↘ Spec (CommRingCat.of ℂ))]
    [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
    [ConnectedSpace C.left] [AlgebraicGeometry.IsNoetherian C.left] :
    ((HodgeAtoms.Chow.closedSubschemeCycle (𝟙 C.left) (1 : ℤ) :
        cyclesOfDimension C.left 1) : AlgebraicCycle C.left ℤ) =
      stable_map_image_cycle.fundamentalCycle C.left := by
  haveI : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  have hred : AlgebraicGeometry.IsReduced C.left := isReduced_of_smooth C.hom
  have hirr : IrreducibleSpace C.left := irreducibleSpace_of_smooth_connectedSpace C.hom
  letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
  have hOrder : Order.krullDim C.left = (1 : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := C.hom) (d := 1)
  have hdim : topologicalKrullDim C.left = (1 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact hOrder
  have hξ : genericPoint C.left ∈ pointsOfDimension C.left (1 : ℤ) :=
    HodgeAtoms.genericPoint_mem_pointsOfDimension_of_smooth (Z := C) 1
  have hgen : genericPoints C.left = {genericPoint C.left} := genericPoints_eq_singleton
  ext y
  have hlhs : ((HodgeAtoms.Chow.closedSubschemeCycle (𝟙 C.left) (1 : ℤ) :
        cyclesOfDimension C.left 1) : AlgebraicCycle C.left ℤ) y =
      if y ∈ pointsOfDimension C.left (1 : ℤ) then
        SchemeFundamentalCyclePreparation.genericComponentLengthCycle C.left y else 0 := by
    unfold HodgeAtoms.Chow.closedSubschemeCycle
    rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesPushforward]
    show (AlgebraicCycle.map (𝟙 C.left) (fun x => Order.height x) (fun y => Order.height y) _) y = _
    rw [AlgebraicCycle.map_id]
    rfl
  rw [hlhs]
  by_cases hy : Order.height y = 1
  · have hmem : y ∈ pointsOfDimension C.left (1 : ℤ) := by
      rw [mem_pointsOfDimension]
      exact ⟨1, hy, by norm_num⟩
    rw [if_pos hmem]
    obtain rfl := (TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint
      ℂ (X := C.left) (n := 1) hdim (x := y)).mp hmem
    have hηgen : genericPoint C.left ∈ genericPoints C.left := by
      rw [hgen]
      exact Set.mem_singleton _
    rw [SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply C.left _ hηgen]
    have hclosure : closure {genericPoint C.left} ∈ irreducibleComponents C.left := by
      rw [genericPoint_closure]
      simp [irreducibleComponents_eq_singleton]
    have hfield := isField_stalk_of_closure_mem_irreducibleComponents C.left
      (genericPoint C.left) hclosure
    letI := hfield.toField
    have hlen : Module.length (C.left.presheaf.stalk (genericPoint C.left))
        (C.left.presheaf.stalk (genericPoint C.left)) = 1 := Module.length_eq_one _ _
    rw [hlen]
    have hη1 : Order.height (genericPoint C.left) = 1 := hy
    show (1 : ℤ) = _
    rw [show stable_map_image_cycle.fundamentalCycle C.left (genericPoint C.left) = 1 from
      if_pos ⟨hclosure, hη1⟩]
  · have hmem : y ∉ pointsOfDimension C.left (1 : ℤ) := by
      rw [mem_pointsOfDimension]
      rintro ⟨n, h1, h2⟩
      have : n = 1 := by exact_mod_cast h2
      subst this
      exact hy h1
    rw [if_neg hmem]
    show (0 : ℤ) = _
    rw [show stable_map_image_cycle.fundamentalCycle C.left y = 0 from
      if_neg (fun h => hy h.2)]

set_option cleanup.letToHave false in
/-- For an ordinary complex degree-two class pulled back to the degeneration blowup, the full
equivariant divisor-degree weight of the pullback class, evaluated on a numerical curve class
`(d, 0)` with zero auxiliary coordinates, equals the mixed Kronecker pairing of the pulled-back
class against the cycle class of `d`. Both sides are additive in `d`; they agree on classes of
smooth connected projective curves, which generate the numerical curve group. -/
@[blueprint "HodgeAtoms.pullbackClass_masterWeight_eq_pairing"]
theorem pullbackClass_masterWeight_eq_pairing
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    [AlgebraicGeometry.IsLocallyNoetherian X.over.left]
    [AlgebraicGeometry.LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ))]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    [PathConnectedSpace (ComplexPoint X.over)]
    [PathConnectedSpace (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))]
    [PathConnectedSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))]
    (ξ₀ : HT (TopCat.of (ComplexPoint X.over)) 2)
    (χ : (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) →+ ℂ)
    (hχ : ∀ β : oneCycleGroup X.over.left,
      χ (QuotientAddGroup.mk'
          (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker) β) =
        mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ₀ (curveCycleClass X β))
    (d : oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) :
    (divisorChild4Weights X I r hr hcodim g gKir).1 (pulledBackClass X.over I r hr hcodim gKir ξ₀)
      (d, 0) = χ d := by
  classical
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  -- both sides are additive in `d`; reduce to classes of curve maps
  let NXk := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let full : NXk × (Fin 3 → ℤ) →+ ℂ :=
    (divisorChild4Weights X I r hr hcodim g gKir).1
      (pulledBackClass X.over I r hr hcodim gKir ξ₀)
  let χ' : NXk × (Fin 3 → ℤ) →+ ℂ := χ.comp (AddMonoidHom.fst NXk (Fin 3 → ℤ))
  show full (d, (0 : Fin 3 → ℤ)) = χ d
  have hP : ((χ' - full).ker).comap (AddMonoidHom.inl NXk (Fin 3 → ℤ)) = ⊤ := by
    refine numericalCurveMapGenerators X.over _ fun C hconn hsm hpr hno hh => ?_
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply,
      AddMonoidHom.inl_apply]
    set d := numericalCurveClassOfMap X.over.hom hh.left with hd
    let : C.left.Over Base := ⟨C.hom⟩
    haveI hsmH : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
    have hred : AlgebraicGeometry.IsReduced C.left := isReduced_of_smooth C.hom
    have hirr : IrreducibleSpace C.left := irreducibleSpace_of_smooth_connectedSpace C.hom
    have hint : AlgebraicGeometry.IsIntegral C.left :=
      isIntegral_of_irreducibleSpace_of_isReduced C.left
    letI : SecondCountableTopology (ComplexPoint C) :=
      generalAnalyticLineBundle_finite_type_second_countable C
    have hprop : IsProper (C.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper C.hom)
    haveI : IsProper (hh.left ≫ X.over.hom) := by
      rw [Over.w hh]
      exact hprop
    haveI : IsProper hh.left := IsProper.of_comp hh.left X.over.hom
    letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
    -- the map to the master blowup
    let f : C ⟶ W[X.over,I] := hh ≫ gKir.infinityComponent
    have hcoord := fun β => congrFun (masterCurveCoordinates_prod X.over I r hr hcodim gKir) β
    obtain ⟨hwt, hfib, hsec, -⟩ :=
      Classical.choose_spec (master_curve_coordinate_equiv X.over I r hr hcodim gKir)
    generalize Classical.choose (master_curve_coordinate_equiv X.over I r hr hcodim gKir) = e
      at hcoord hfib
    have hd' : d = QuotientAddGroup.mk'
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
        (stable_map_image_cycle.imageCycle hh.left) := rfl
    have he : (masterCurveCoordinates X.over I r hr hcodim gKir).symm
        ((MasterCurveCoordinate.finAddEquiv NXk).symm (d, (0 : Fin 3 → ℤ))) =
          e.symm (d, 0, 0, 0) := by
      apply e.injective
      rw [e.apply_symm_apply, ← hcoord, Function.comp_apply, AddEquiv.apply_symm_apply,
        MasterCurveCoordinate.finAddEquiv_symm_apply, MasterCurveCoordinate.prodAddEquiv_apply]
      rfl
    have hc : _ = _ := masterInfinityCurve_coordinates X.over I r hr hcodim gKir C hh
    have h4 := congrArg Prod.fst hc
    have h2 := congrFun (congrArg Prod.snd hc) 0
    have h3 := congrFun (congrArg Prod.snd hc) 1
    have hv : e (masterFibreCurveClass W[X.over,I] C f) = (d, 0, 0, 0) :=
      (hfib C f).trans (congrArg₂ Prod.mk h4
        (congrArg₂ Prod.mk h2 (congrArg₂ Prod.mk h3 rfl)))
    -- the fundamental class of the curve
    let fundC : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint C)) 2 :=
      Classical.choose (integral_complex_fundamental_class 1 C)
    have hchart := (Classical.choose_spec (integral_complex_fundamental_class 1 C)).1
    have hfund : fundC = Classical.choose
        (ExistsUnique.exists (integral_complex_fundamental_class 1 C)) :=
      ExistsUnique.unique (integral_complex_fundamental_class 1 C)
        (Classical.choose_spec (integral_complex_fundamental_class 1 C)).1
        (Classical.choose_spec (ExistsUnique.exists (integral_complex_fundamental_class 1 C)))
    -- the push-forward curve class is generated by the infinity-component inclusion
    let H₂F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
    let σ : AlgebraicTopology.Singular.Homology ℤ (borelApproximation (ComplexPoint X.over) 2) 2 :=
      (H₂F.map (TopCat.ofHom (Point.continuousMap hh) ≫
        borelFibreInclusion (ComplexPoint X.over) 2)).hom fundC
    have hinf : ∀ (t : ℂˣ) (y : ComplexPoint X.over),
        Point.continuousMap gKir.infinityComponent (t • y) =
          t • Point.continuousMap gKir.infinityComponent y :=
      masterFixedInclusion_equivariant gKir (coprod.inl ≫ coprod.inl)
        (iF := gKir.infinityComponent) (by simp)
    have hβ : (H₂F.map (TopCat.ofHom (Point.continuousMap f) ≫
        borelFibreInclusion (ComplexPoint W[X.over,I]) 2)).hom fundC ∈
        borelGeneratedCurveSubgroup W[X.over,I] := by
      apply AddSubgroup.subset_closure
      left
      exact ⟨C, hsm, hpr, hconn, f, rfl⟩
    have hpush : (H₂F.map
          (borelApproximationMap (Point.continuousMap gKir.infinityComponent) hinf 2)).hom σ =
        (H₂F.map (TopCat.ofHom (Point.continuousMap f) ≫
          borelFibreInclusion (ComplexPoint W[X.over,I]) 2)).hom fundC := by
      show (H₂F.map
          (borelApproximationMap (Point.continuousMap gKir.infinityComponent) hinf 2)).hom
          ((H₂F.map (TopCat.ofHom (Point.continuousMap hh) ≫
            borelFibreInclusion (ComplexPoint X.over) 2)).hom fundC) = _
      rw [← ModuleCat.comp_apply, ← Functor.map_comp, Category.assoc,
        borelFibreInclusion_borelApproximationMap_comp, ← Category.assoc, ← TopCat.ofHom_comp,
        ← Point_continuousMap_comp]
    have hf₃ : (H₂F.map (finiteModelProjection (ComplexPoint X.over)
          (fun _ _ => rfl) 2)).hom σ =
        (H₂F.map (TopCat.ofHom (Point.continuousMap hh))).hom fundC := by
      show (H₂F.map (finiteModelProjection (ComplexPoint X.over) (fun _ _ => rfl) 2)).hom
          ((H₂F.map (TopCat.ofHom (Point.continuousMap hh) ≫
            borelFibreInclusion (ComplexPoint X.over) 2)).hom fundC) = _
      rw [← ModuleCat.comp_apply, ← Functor.map_comp, Category.assoc,
        borelFibreInclusion_comp_finiteModelProjection (ComplexPoint X.over) (fun _ _ => rfl) 2,
        Category.comp_id]
    -- the restriction of the pulled back class to the Borel model
    let f₂ : borelApproximation (ComplexPoint X.over) 2 ⟶ TopCat.of (ComplexPoint X.over) :=
      finiteModelProjection (ComplexPoint X.over) (fun _ _ => rfl) 2
    have hφ := (pulledBackClass_restrictions X.over I r hr hcodim gKir hKir ξ₀).1
    have hoba := ordinaryToBorelCohomology_apply_of (ComplexPoint X.over) (fun _ _ => rfl) 2 ξ₀
    rw [hoba] at hφ
    rw [zero_smul, add_zero] at hφ
    have hρ := DirectSum.of_injective
      (β := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X.over) k : Type))
      2 hφ
    -- the cycle class of the image cycle is the push-forward of the fundamental class
    have hclosed : ((HodgeAtoms.Chow.closedSubschemeCycle (𝟙 C.left) (1 : ℤ) :
          cyclesOfDimension C.left 1) : AlgebraicCycle C.left ℤ) =
        stable_map_image_cycle.fundamentalCycle C.left :=
      fundamentalCycle_eq_closedSubschemeCycle_one C
    have hcyc : TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ hh.left
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 C.left) (1 : ℤ)) =
          AddSubgroup.inclusion (curveCycleIncl X) (stable_map_image_cycle.imageCycle hh.left) := by
      apply Subtype.ext
      rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap]
      show AlgebraicCycle.map hh.left (fun x => Order.height x) (fun y => Order.height y)
          ((HodgeAtoms.Chow.closedSubschemeCycle (𝟙 C.left) (1 : ℤ) :
            cyclesOfDimension C.left 1) : AlgebraicCycle C.left ℤ) =
        AlgebraicCycle.map hh.left (fun x => Order.height x) (fun y => Order.height y)
          (stable_map_image_cycle.fundamentalCycle C.left)
      rw [hclosed]
    have hcleq : curveCycleClass X (stable_map_image_cycle.imageCycle hh.left) =
        AlgebraicTopology.Singular.homologyMap ℚ 2 (complexAnalytification.map hh)
          (rationalFundamentalClass 1 C) := by
      have hPush := projectiveCycleClass_proper_pushforward C X.over hh 1
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 C.left) (1 : ℤ)))
      rw [TensorProduct.map_tmul] at hPush
      simp only [LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap,
        HodgeAtoms.Chow.ChowGroup.map_cycleClass] at hPush
      have hPushL := congrArg (fun z => HodgeAtoms.projectiveCycleClass X.over 1
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass z)) hcyc
      have hPushC := congrArg (fun z => AlgebraicTopology.Singular.homologyMap ℚ 2
        (complexAnalytification.map hh) z)
        (HodgeAtoms.Stack.projectiveCycleClass_closedSubschemeCycle_of_smooth C)
      have hPush' := hPushL.symm.trans (hPush.trans hPushC)
      refine (show curveCycleClass X (stable_map_image_cycle.imageCycle hh.left) =
          HodgeAtoms.projectiveCycleClass X.over 1
            ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
              (AddSubgroup.inclusion (curveCycleIncl X)
                (stable_map_image_cycle.imageCycle hh.left))) from ?_).trans hPush'
      simp only [curveCycleClass, curveRatClass, curveChowClass,
        LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, AddMonoidHom.comp_apply]
    -- both sides evaluated against the complexification of the fundamental class
    have hL : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ₀
          (curveCycleClass X (stable_map_image_cycle.imageCycle hh.left)) =
        ((TopCat.of (ComplexPoint X.over)).singularKronecker ℂ 2 ξ₀).hom
          (integralToComplexHomology (ComplexPoint X.over) 2
            ((H₂F.map (TopCat.ofHom (Point.continuousMap hh))).hom fundC)) := by
      rw [hcleq]
      change mixedKroneckerPairing ℂ (complexAnalytification.obj X.over) 2 ξ₀
          (AlgebraicTopology.Singular.homologyMap ℚ 2 (complexAnalytification.map hh)
            (rationalFundamentalClass 1 C)) = _
      rw [← mixedKroneckerPairing_naturality ℂ (complexAnalytification.map hh) 2 ξ₀
          (rationalFundamentalClass 1 C)]
      change mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint C)) 2
          ((TopCat.singularCohomologyMap (complexAnalytification.map hh) 2) ξ₀)
          (rationalFundamentalClass 1 C) = _
      rw [mixedKroneckerPairing_rationalFundamentalClass_eq_of_intFundamentalClass
        1 C fundC hchart ((TopCat.singularCohomologyMap (complexAnalytification.map hh) 2) ξ₀)]
      show ((TopCat.of (ComplexPoint C)).singularKronecker ℂ 2
          ((TopCat.singularCohomologyMap (complexAnalytification.map hh) 2) ξ₀)).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1
            (TopCat.of (ComplexPoint C)) (2 * 1) fundC) = _
      show ((TopCat.of (ComplexPoint C)).singularKronecker ℂ 2
          ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap hh)) 2) ξ₀)).hom
          (integralToComplexHomology (ComplexPoint C) 2 fundC) = _
      exact singularKronecker_integralToComplexHomology_naturality
        (TopCat.ofHom (Point.continuousMap hh)) ξ₀ fundC
    have hR : (divisorChild4Weights X I r hr hcodim g gKir).1
          (pulledBackClass X.over I r hr hcodim gKir ξ₀)
          (QuotientAddGroup.mk' (⨅ L : InvertibleSheaf X.over.left,
            (oneCyclePairing X.over.hom L).ker) (stable_map_image_cycle.imageCycle hh.left),
            (0 : Fin 3 → ℤ)) =
        ((TopCat.of (ComplexPoint X.over)).singularKronecker ℂ 2 ξ₀).hom
          (integralToComplexHomology (ComplexPoint X.over) 2
            ((H₂F.map (TopCat.ofHom (Point.continuousMap hh))).hom fundC)) := by
      rw [divisorChild4Weights_fst X I r hr hcodim g gKir (pulledBackClass X.over I r hr hcodim gKir ξ₀)]
      show ((masterNumericalCharacter W[X.over,I] (pulledBackClass X.over I r hr hcodim gKir ξ₀)
            (masterNumericalPairingKernel X.over I r hr hcodim gKir (pulledBackClass X.over I r hr hcodim gKir ξ₀))).comp
          ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp
            (MasterCurveCoordinate.finAddEquiv NXk).symm.toAddMonoidHom))
          (QuotientAddGroup.mk' (⨅ L : InvertibleSheaf X.over.left,
            (oneCyclePairing X.over.hom L).ker) (stable_map_image_cycle.imageCycle hh.left),
            (0 : Fin 3 → ℤ)) = _
      show ((masterNumericalCharacter W[X.over,I] (pulledBackClass X.over I r hr hcodim gKir ξ₀)
            (masterNumericalPairingKernel X.over I r hr hcodim gKir (pulledBackClass X.over I r hr hcodim gKir ξ₀))).comp
          ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp
            (MasterCurveCoordinate.finAddEquiv NXk).symm.toAddMonoidHom))
          (d, (0 : Fin 3 → ℤ)) = _
      simp only [AddMonoidHom.comp_apply]
      change masterNumericalCharacter W[X.over,I] (pulledBackClass X.over I r hr hcodim gKir ξ₀)
            (masterNumericalPairingKernel X.over I r hr hcodim gKir (pulledBackClass X.over I r hr hcodim gKir ξ₀))
          ((masterCurveCoordinates X.over I r hr hcodim gKir).symm
            ((MasterCurveCoordinate.finAddEquiv NXk).symm (d, (0 : Fin 3 → ℤ)))) = _
      rw [he, ← hv, AddEquiv.symm_apply_apply]
      have hfibclass : masterFibreCurveClass W[X.over,I] C f =
          QuotientAddGroup.mk ⟨(H₂F.map (TopCat.ofHom (Point.continuousMap f) ≫
            borelFibreInclusion (ComplexPoint W[X.over,I]) 2)).hom fundC, by
            apply AddSubgroup.subset_closure
            left
            exact ⟨C, hsm, hpr, hconn, f, rfl⟩⟩ := rfl
      rw [hfibclass]
      set pushed := (H₂F.map (TopCat.ofHom (Point.continuousMap f) ≫
        borelFibreInclusion (ComplexPoint W[X.over,I]) 2)).hom fundC
      have hβ2 : (H₂F.map
            (borelApproximationMap (Point.continuousMap gKir.infinityComponent) hinf 2)).hom σ =
          pushed := hpush
      have hmem : pushed ∈ borelGeneratedCurveSubgroup W[X.over,I] := hβ
      refine (masterNumericalCharacter_mk W[X.over,I] (pulledBackClass X.over I r hr hcodim gKir ξ₀)
        (masterNumericalPairingKernel X.over I r hr hcodim gKir (pulledBackClass X.over I r hr hcodim gKir ξ₀))
        ⟨pushed, hmem⟩).trans ?_
      change ((borelApproximation (ComplexPoint W[X.over,I]) 2).singularKronecker ℂ 2
          (pulledBackClass X.over I r hr hcodim gKir ξ₀)).hom
        (integralToComplexHomology (borelApproximation (ComplexPoint W[X.over,I]) 2) 2 pushed) = _
      rw [← hβ2]
      refine ((singularKronecker_integralToComplexHomology_naturality
          (borelApproximationMap (Point.continuousMap gKir.infinityComponent) hinf 2)
          (pulledBackClass X.over I r hr hcodim gKir ξ₀) σ).symm).trans ?_
      have hρ' : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) 2).map
            (borelApproximationMap (Point.continuousMap gKir.infinityComponent) hinf 2).op
            (pulledBackClass X.over I r hr hcodim gKir ξ₀) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (finiteModelProjection (ComplexPoint X.over) (fun _ _ => rfl) 2) 2).hom ξ₀ := hρ
      rw [hρ']
      refine (singularKronecker_integralToComplexHomology_naturality f₂ ξ₀ σ).trans ?_
      rw [hf₃]
    rw [hd', sub_eq_zero]
    show χ (QuotientAddGroup.mk' (⨅ L : InvertibleSheaf X.over.left,
        (oneCyclePairing X.over.hom L).ker) (stable_map_image_cycle.imageCycle hh.left)) = _
    rw [hχ (stable_map_image_cycle.imageCycle hh.left)]
    show mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ₀
        (curveCycleClass X (stable_map_image_cycle.imageCycle hh.left)) = _
    rw [hL, ← hR]
  have hmem : d ∈ ((χ' - full).ker).comap (AddMonoidHom.inl NXk (Fin 3 → ℤ)) := by
    rw [hP]
    exact AddSubgroup.mem_top d
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply,
    AddMonoidHom.inl_apply] at hmem
  rw [sub_eq_zero] at hmem
  show full (d, (0 : Fin 3 → ℤ)) = χ d
  simpa [χ', full] using hmem.symm

end HodgeAtoms

