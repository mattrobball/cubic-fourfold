module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_linearity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_degree_dichotomy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_zero_cycle_constant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_zero_pairing_zero_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.api
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberComponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberFamilyOf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_of_parametrization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_locus_fiber_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.degree_zero_primary_vanishing.degree_zero_fiber_constant
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.ResidueDegree
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- For height weights and proper maps, cycle-pushforward coefficients are multiplicative. -/
theorem mapCoeff_height_comp {X Y Z : Scheme.{0}} (h : X ⟶ Y) (f : Y ⟶ Z)
    [IsProper h] [IsProper f] (x : X) :
    AlgebraicCycle.mapCoeff (h ≫ f) Order.height Order.height x =
      AlgebraicCycle.mapCoeff f Order.height Order.height (h x) *
        AlgebraicCycle.mapCoeff h Order.height Order.height x := by
  unfold AlgebraicCycle.mapCoeff
  rw [Scheme.Hom.residueDegree_comp]
  have hh : Order.height (h x) ≤ Order.height x :=
    SpecializingMap.height_apply_le_height h.isClosedMap.specializingMap x
  have hf : Order.height (f (h x)) ≤ Order.height (h x) :=
    SpecializingMap.height_apply_le_height f.isClosedMap.specializingMap (h x)
  by_cases hA : Order.height x = Order.height (f (h x))
  · have hB : Order.height (h x) = Order.height (f (h x)) := le_antisymm (hA ▸ hh) hf
    have hC : Order.height x = Order.height (h x) :=
      le_antisymm ((le_of_eq hA).trans hf) hh
    simp [hA, hB, hC]
  · have hnot : ¬ (Order.height (h x) = Order.height (f (h x)) ∧
        Order.height x = Order.height (h x)) := by
      rintro ⟨hB, hC⟩
      exact hA (hC.trans hB)
    by_cases hB : Order.height (h x) = Order.height (f (h x))
    · have hC : Order.height x ≠ Order.height (h x) := by
        intro hC; exact hA (hC.trans hB)
      simp [hA, hB, hC]
    · simp [hA, hB]

/-- Push a one-cycle forward along a proper morphism with height weights. -/
noncomputable def pushOneCycle {V W : Scheme.{0}} {v : V ⟶ Spec (CommRingCat.of ℂ)}
    {w : W ⟶ Spec (CommRingCat.of ℂ)} (f : V ⟶ W) [IsProper f]
    (hbase : f ≫ w = v) (z : oneCycleGroup V) : oneCycleGroup W :=
  ⟨AlgebraicCycle.map f (fun x : V => Order.height x)
      (fun y : W => Order.height y) z.1, by
    rw [oneCycleGroup_mem_iff]
    exact properCycleMap_support f hbase z⟩

/-- The image cycle of a composite of a curve map and a proper map is the pushforward of the
image cycle. -/
theorem imageCycle_comp_over {P Y B : Over (Spec (CommRingCat.of ℂ))}
    [IsNoetherian P.left] (h : P ⟶ Y) (f : Y ⟶ B)
    [IsProper h.left] [IsProper f.left] (hbase : f.left ≫ B.hom = Y.hom) :
    imageCycle (h.left ≫ f.left) = pushOneCycle f.left hbase (imageCycle h.left) := by
  apply Subtype.ext
  change AlgebraicCycle.map (h.left ≫ f.left) (fun x : P.left => Order.height x)
      (fun y : B.left => Order.height y) (fundamentalCycle P.left) =
    AlgebraicCycle.map f.left (fun x : Y.left => Order.height x)
      (fun y : B.left => Order.height y)
      (AlgebraicCycle.map h.left (fun x : P.left => Order.height x)
        (fun y : Y.left => Order.height y) (fundamentalCycle P.left))
  exact AlgebraicCycle.map_comp (f := h.left) (g := f.left)
    (wx := fun x : P.left => Order.height x)
    (wy := fun y : Y.left => Order.height y)
    (wz := fun y : B.left => Order.height y) (c := fundamentalCycle P.left)
    (fun x => mapCoeff_height_comp h.left f.left x)

/-- If the map from the projective line to a target is constant on complex points, it is
constant as a scheme map. -/
theorem curve_map_eq_const_of_continuousMap_const
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (g : Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) ⟶ Y)
    (y : ComplexPoint Y)
    (h : Point.continuousMap g =
      ContinuousMap.const
        (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))))) y) :
    g.left = (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))).hom ≫ y.left := by
  classical
  let S : Scheme.{0} := Spec (CommRingCat.of ℂ)
  let P1 : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  letI : P1.left.Over S := ⟨P1.hom⟩
  haveI hcurve : P1.left.IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
  haveI : IsIntegral P1.left := hcurve.toIsIntegral
  haveI : IsReduced P1.left := inferInstance
  haveI : LocallyOfFiniteType P1.hom :=
    inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S))
  haveI : LocallyOfFiniteType (g.left ≫ Y.hom) := by
    rw [Over.w g]
    exact inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S))
  refine AlgebraicGeometry.ext_of_apply_eq (K := ℂ) (X := P1.left) (Y := Y.left)
    (i := Y.hom) (f := g.left) (g := P1.hom ≫ y.left)
    (S := Set.univ) ⟨Set.univ, Set.univ, isOpen_univ, isClosed_univ, by simp⟩ dense_univ ?_ ?_
  · intro x _ hx
    let q : ComplexPoint P1 := Over.homMk (AlgebraicGeometry.pointOfClosedPoint P1.hom x hx)
      (AlgebraicGeometry.pointOfClosedPoint_comp P1.hom x hx)
    have hq : q.underlying = x := by
      change AlgebraicGeometry.pointOfClosedPoint P1.hom x hx (IsLocalRing.closedPoint ℂ) = x
      exact AlgebraicGeometry.pointOfClosedPoint_apply P1.hom x hx _
    have h1 := congrArg Point.underlying (congrFun (congrArg DFunLike.coe h) q)
    change Point.underlying (Point.continuousMap g q) = Point.underlying y at h1
    have h2 : Point.underlying (Point.continuousMap g q) = g.left x := by
      change Point.underlying (Point.map g q) = g.left x
      rw [Point.underlying_map, hq]
    have h3 : Point.underlying y = y.left (IsLocalRing.closedPoint ℂ) := rfl
    rw [h2, h3] at h1
    have hp : P1.hom x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    show g.left x = (P1.hom ≫ y.left) x
    rw [Scheme.Hom.comp_apply, hp, h1]
    rfl
  · show g.left ≫ Y.hom = (P1.hom ≫ y.left) ≫ Y.hom
    rw [Over.w g, Category.assoc, Over.w y]
    exact (Category.comp_id _).symm

/-- Membership of a one-cycle in the numerical kernel forces every line-bundle pairing to
vanish. -/
theorem oneCyclePairing_eq_zero_of_quotient_eq_zero
    {V : Scheme.{0}} {v : V ⟶ Spec (CommRingCat.of ℂ)} [IsProper v]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V) (z : oneCycleGroup V)
    (h : (QuotientAddGroup.mk z :
      oneCycleGroup V ⧸ (⨅ L' : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
        (oneCyclePairing v L').ker)) = 0) :
    oneCyclePairing v L z = 0 := by
  have hmem : z ∈ (⨅ L' : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
      (oneCyclePairing v L').ker) := by
    have := (QuotientAddGroup.mk_eq_zero_iff).mp h
    simpa using this
  have hmem' := (AddSubgroup.mem_iInf.mp hmem) L
  simpa [AddMonoidHom.mem_ker] using hmem'

/-- A degree-`β` stable map over `Spec ℂ` whose numerical class is `d` has its evaluations
equal after composing with a proper map `f` for which `f_* d = 0`. -/
theorem contracted_evaluation_eq
    (Y B : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    [ModObj (T).X B.over] [MulAction ℂˣ (ComplexPoint B.over)]
    [ContinuousSMul ℂˣ (ComplexPoint B.over)]
    (f : Y.over ⟶ B.over) [IsProper f.left]
    (hbase : f.left ≫ B.structureMap = Y.structureMap)
    (hfT : IsModHom (T).X f)
    (hf : ∀ (t : ℂˣ) (y : ComplexPoint Y.over),
      Point.continuousMap f (t • y) = t • Point.continuousMap f y)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d)
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj
        ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩)
    (i j : Fin n) :
    degreeEvaluationOver Y n β (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) i ξ ≫ f =
      degreeEvaluationOver Y n β (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) j ξ ≫ f := by
  classical
  let S : Scheme.{0} := Spec (CommRingCat.of ℂ)
  let B₀ : Over S := Over.mk (𝟙 S)
  let s₀ : ComplexPoint B₀ := 𝟙 B₀
  let P1 : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  have hB₀_lft : LocallyOfFiniteType B₀.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  have hB₀_qc : QuasiCompact B₀.hom :=
    inferInstanceAs (QuasiCompact (𝟙 S))
  letI : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
  letI : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension B.structureMap).choose B.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension B.structureMap).choose_spec
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology Y.over
  letI : SecondCountableTopology (ComplexPoint B.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology B.over
  -- The fiber class of ξ at the unique point of the base is β.
  have hclass : complexFiberClass Y.over B₀ n ξ.obj s₀ = β := by
    have hft := (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.1 B₀ β
    have htop : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n B₀ ξ.obj β = ⊤ := by
      have h1 : (markedMapDegreeObjectProperty Y.structureMap n β).prop ⟨op B₀⟩ ξ.obj :=
        ξ.property.1
      rw [hft] at h1
      exact h1
    have hmem : s₀.underlying ∈
        markedMapDegreeLocus Y.scheme Y.structureMap n B₀ hB₀_lft ξ.obj β := by
      change s₀.underlying ∈
        (finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n B₀ ξ.obj β : Set B₀.left)
      rw [htop]
      trivial
    exact complexFiberClass_eq_of_mem_markedMapDegreeLocus Y.over B₀ n ξ.obj β s₀ hmem
  -- A parametrization of the fiber components.
  obtain ⟨p₀⟩ := complexFiberParametrization_nonempty Y.over (S := B₀) n ξ.obj s₀
  let g : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀) → (P1 ⟶ Y.over) :=
    complexFiberFamilyOf Y.over (S := B₀) n ξ.obj s₀ p₀
  have hβ_eq : stableMapHomologyClass Y.over
      (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀)
      (fun v => Point.continuousMap (g v)) = β := by
    exact (complexFiberClass_eq_of_parametrization Y.over B₀ n ξ.obj s₀ p₀).symm.trans hclass
  -- An ample line bundle on the target B.
  haveI : IsGrothendieckProjective (B.over.left ↘ Spec (.of ℂ)) :=
    smoothProjectiveComplexVariety_isGrothendieckProjective B
  obtain ⟨L, hL⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ B.over.left
  let fL : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L
  let dY : ℕ := (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose
  let dB : ℕ := (Smooth.exists_smoothOfRelativeDimension B.structureMap).choose
  -- A stable map over Spec ℂ witnessing the numerical class d of β has zero L-pairing after
  -- pushing forward to B.
  have hpush_zero : ∀ (n' : ℕ) (L' : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme)
      (F' : Stack.GenusZeroStableMap Y.over n' β B₀)
      (hF' : QuotientAddGroup.mk (markedMapPointImageCycle Y.over.hom F'.toStableMap.obj) = d.val),
      oneCyclePairing B.over.hom L'
        (pushOneCycle f.left hbase
          (markedMapPointImageCycle Y.over.hom F'.toStableMap.obj)) = 0 := by
    intro n' L' F' hF'
    have hd' : properNumericalCurvePushforward f.left hbase
        (QuotientAddGroup.mk
          (markedMapPointImageCycle Y.over.hom F'.toStableMap.obj)) = 0 := by
      rw [hF']
      exact hd
    rw [properNumericalCurvePushforward_mk] at hd'
    exact oneCyclePairing_eq_zero_of_quotient_eq_zero L'
      (pushOneCycle f.left hbase
        (markedMapPointImageCycle Y.over.hom F'.toStableMap.obj)) hd'
  -- The β-pairing against `f^* L` is zero.
  have hKR : ((TopCat.of (ComplexPoint Y.over)).integralKronecker 2
      (((TopCat.of (ComplexPoint Y.over)).integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass Y.over dY fL))))
      (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 β) = 0 := by
    unfold representedStableMapHomologyClasses at hβ
    obtain ⟨n', F', hF'⟩ := hβ
    have hp := stableMapPointImageCycle_pairing Y.over dY fL F'
    have hgoal : oneCyclePairing Y.over.hom fL
          (markedMapPointImageCycle Y.over.hom F'.toStableMap.obj) =
        oneCyclePairing B.over.hom L
          (pushOneCycle f.left hbase
            (markedMapPointImageCycle Y.over.hom F'.toStableMap.obj)) := by
      let z : oneCycleGroup Y.scheme :=
        markedMapPointImageCycle Y.over.hom F'.toStableMap.obj
      have hpp := oneCyclePairing_pushforward (V := Y.scheme) (W := B.scheme)
        (v := Y.structureMap) (w := B.structureMap) f.left hbase L z
      simpa [z, fL, pushOneCycle] using hpp.symm
    rw [← hp]
    exact hgoal.trans (hpush_zero n' L F' hF')
  letI : P1.left.Over S := ⟨P1.hom⟩
  have hP1_lft : LocallyOfFiniteType P1.hom :=
    inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S))
  have hP1_qc : QuasiCompact P1.hom :=
    inferInstanceAs (QuasiCompact (ProjectiveSpace.toBase (Fin 2) S))
  have hP1_prop : IsProper P1.hom :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  haveI : IsNoetherian P1.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian P1.hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace P1.hom }
  -- Sum of pairings of the fiber components after composing with f is zero.
  have hsumY : ∑ v : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀),
      oneCyclePairing Y.over.hom fL (imageCycle (g v).left) = 0 := by
    rw [← map_sum]
    have hcompat := homologicalClassCompatibility Y.over dY (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀) g fL
    dsimp only at hcompat
    rw [hcompat]
    have hpair := HodgeAtoms.IntegralKronecker.pairing_eq_singularKronecker
      (TopCat.of (ComplexPoint Y.over)) 2
      (HodgeAtoms.algebraicLineBundleFirstChernClass Y.over dY fL)
      (stableMapHomologyClass Y.over (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀) (fun v => Point.continuousMap (g v)))
    change ((TopCat.of (ComplexPoint Y.over)).singularKronecker ℤ 2
      ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
        (HodgeAtoms.algebraicLineBundleFirstChernClass Y.over dY fL))).hom
      (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2
        (stableMapHomologyClass Y.over (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀) (fun v => Point.continuousMap (g v)))) = 0
    rw [← hpair, hβ_eq]
    exact hKR
  have hsum_zero : ∑ v : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀),
      oneCyclePairing B.over.hom L (imageCycle (g v ≫ f).left) = 0 := by
    rw [← hsumY]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hgp : IsProper (g v).left := by
      have : IsProper ((g v).left ≫ Y.over.hom) := by
        rw [Over.w (g v)]
        exact hP1_prop
      exact IsProper.of_comp (g v).left Y.over.hom
    haveI : IsProper (g v).left := hgp
    have hcomp := imageCycle_comp_over (g v) f hbase
    have hcomp_apply : (g v ≫ f).left = (g v).left ≫ f.left := rfl
    rw [hcomp_apply, hcomp]
    simpa [pushOneCycle, fL] using
      oneCyclePairing_pushforward f.left hbase L (imageCycle (g v).left)
  -- Every component has nonnegative L-degree, and zero degree forces constancy.
  have hcomp_nonneg_and_const : ∀ v : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀),
      0 ≤ oneCyclePairing B.over.hom L (imageCycle (g v ≫ f).left) ∧
      (oneCyclePairing B.over.hom L (imageCycle (g v ≫ f).left) = 0 →
        ∃ yv : B.scheme, IsClosed ({yv} : Set B.scheme) ∧
          ∀ x : P1.left, (g v ≫ f).left x = yv) := by
    intro v
    have hdich := rationalCurveDegreeDichotomy B L hL (g v ≫ f)
    refine ⟨hdich.1, fun hzero => ?_⟩
    have hcyc := rationalCurveZeroPairingZeroCycle B L hL (g v ≫ f) hzero
    have hconst := rationalCurveZeroCycleConstant B P1
      (HodgeAtoms.projectiveLine_isCurveOver) (g v ≫ f) hcyc
    obtain ⟨y, hy⟩ := hconst
    have hmap := curve_map_eq_const_of_continuousMap_const B.over (g v ≫ f) y hy
    refine ⟨y.underlying, ?_, ?_⟩
    · have hyclosed : y.underlying ∈ closedPoints B.scheme := by
        let ye := (pointEquivClosedPoint B.structureMap) ⟨y.left, y.w⟩
        have hye : (ye : B.scheme) = y.underlying := by
          exact (pointEquivClosedPoint_apply_coe B.structureMap ⟨y.left, y.w⟩).symm
        rw [← hye]
        exact ye.property
      exact mem_closedPoints_iff.mp hyclosed
    · intro x
      rw [hmap, Scheme.Hom.comp_apply]
      change y.left (P1.hom x) = y.underlying
      have hp : P1.hom x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      rw [hp]
      rfl
  have hall_const : ∀ v : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀), ∃ yv : B.scheme, IsClosed ({yv} : Set B.scheme) ∧
      ∀ x : P1.left, (g v ≫ f).left x = yv := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ => (hcomp_nonneg_and_const v).1)).mp hsum_zero
    intro v
    exact (hcomp_nonneg_and_const v).2 (hzero v (Finset.mem_univ v))
  -- Fiber geometry on D = pullback ξ.curve.toBase (𝟙 S).
  let eta := (Stack.markedMapPull Y.structureMap n s₀).obj ξ.obj
  let π := ξ.obj.of.obj.curve.toBase
  let D := pullback π s₀.left
  let ρ : D ⟶ S := pullback.snd π s₀.left
  let fiberToY : Over.mk eta.of.obj.curve.toBase ⟶ Y.over :=
    Over.homMk (eta.of.obj.map ≫ pullback.fst Y.structureMap (𝟙 S)) (by
      change (eta.of.obj.map ≫ pullback.fst Y.structureMap (𝟙 S)) ≫ Y.structureMap =
        eta.of.obj.curve.toBase
      rw [Category.assoc, pullback.condition, Category.comp_id]
      exact eta.of.obj.w)
  have hPrest_π : PrestableFamily π := ξ.obj.of.obj.curve.prestableFamily
  have hPrest_ρ : PrestableFamily ρ := inferInstanceAs (PrestableFamily (pullback.snd π s₀.left))
  have hProp_ρ : IsProper ρ := inferInstance
  let hD_over : D.Over S := ⟨ρ⟩
  have hD_prop : IsProper (D ↘ S) := hProp_ρ
  have hS_sub : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have hS_nonempty : Nonempty S := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  have hD_conn : ConnectedSpace D := GeometricallyConnected.connectedSpace_of_subsingleton (f := ρ)
  have hD_nonempty : Nonempty D := inferInstance
  have hnod := prestableFamily_geometricFiber_nodal π ℂ s₀.left
  have hD_red : AlgebraicGeometry.IsReduced D := hnod.1
  have hPure : TauCeti.IsPureDimensional 1 D := TauCeti.isPureDimensional_iff.mpr hnod.2.1
  have hpa : arithmeticGenus ℂ D (pure_dimension_one_bound D hPure) = 0 :=
    (arithmetic_genus_formula ℂ D hPure).2.2.mpr (ξ.obj.of.property ℂ s₀.left)
  have hS_lnoeth : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of ℂ)))
  have hS_comp : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  have hD_lnoeth : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  have hD_comp : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
  have hD_noeth : AlgebraicGeometry.IsNoetherian D := {}
  have hFinV : Finite (irreducibleComponents D) := finite_irreducibleComponents_of_isNoetherian
  -- Each irreducible component of D maps to a single point of B under f ∘ fiberToY.
  have hcomp_f_const : ∀ v : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀), ∃ yv : B.scheme, IsClosed ({yv} : Set B.scheme) ∧
      ∀ x ∈ v.1, f.left (fiberToY.left x) = yv := by
    intro v
    obtain ⟨yv, hycl, hgv⟩ := hall_const v
    refine ⟨yv, hycl, ?_⟩
    let p := p₀
    haveI := complexFiberGenericPoint_quasiCompact Y.over (S := B₀) n ξ.obj s₀
    haveI := complexFiberGenericPoint_quasiSeparated Y.over (S := B₀) n ξ.obj s₀
    haveI := complexFiberNormalization_isNoetherian Y.over (S := B₀) n ξ.obj s₀
    have hclosure := p.closure_image v
    have hZ_sub_open : p.component v ⊆
        ((pullback ξ.obj.of.obj.curve.toBase s₀.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
          (p.component v)).carrier := by
      obtain ⟨_, _, _, -, -, hcompN⟩ := generic_point_normalization_geometry ℂ D ρ hnod.2.1
      exact (hcompN (p.component v) (p.component_mem v)).1.ge
    have hImg_sub :
        (pullback ξ.obj.of.obj.curve.toBase s₀.left).fromGenericPointScheme.fromNormalization ''
          p.component v ⊆ (f.left ∘ fiberToY.left) ⁻¹' {yv} := by
      rintro _ ⟨z, hz, rfl⟩
      let z' :
          ((pullback ξ.obj.of.obj.curve.toBase s₀.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
            (p.component v)).toScheme := ⟨z, hZ_sub_open hz⟩
      have h1 : (p.iso v).hom ((p.iso v).inv z') = z' := by
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
      have hgv_p : (g v).left ((p.iso v).inv z') =
          fiberToY.left ((pullback ξ.obj.of.obj.curve.toBase s₀.left).fromGenericPointScheme.fromNormalization z) := by
        change (complexFiberFamilyOf Y.over (S := B₀) n ξ.obj s₀ p v).left _ = _
        rw [complexFiberFamilyOf_left]
        simp only [Scheme.Hom.comp_apply]
        erw [h1]
        rfl
      show f.left (fiberToY.left _) = yv
      rw [← hgv_p]
      simpa [Over.comp_left] using hgv _
    have hcl_sub : v.1 ⊆ (f.left ∘ fiberToY.left) ⁻¹' {yv} := by
      rw [← hclosure]
      exact closure_minimal hImg_sub (hycl.preimage (f.left.continuous.comp fiberToY.left.continuous))
    exact fun x hx => hcl_sub hx
  -- Connectedness of D makes f ∘ fiberToY constant on all of D.
  obtain ⟨x_init⟩ := hD_nonempty
  have hcov : ∀ x : D, ∃ v : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀), x ∈ v.1 := by
    intro x
    have hx : x ∈ ⋃₀ irreducibleComponents D := by
      rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨Z, hZ, hxZ⟩ := Set.mem_sUnion.mp hx
    exact ⟨⟨Z, hZ⟩, hxZ⟩
  obtain ⟨v₀, hv₀⟩ := hcov x_init
  let yOf : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀) → B.scheme := fun v => (hcomp_f_const v).choose
  have hyOf_cl : ∀ v : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀), IsClosed ({yOf v} : Set B.scheme) :=
    fun v => (hcomp_f_const v).choose_spec.1
  have hyOf_eq : ∀ v : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀), ∀ x ∈ v.1, f.left (fiberToY.left x) = yOf v :=
    fun v => (hcomp_f_const v).choose_spec.2
  let y0 : B.scheme := yOf v₀
  let A : Set D := (f.left ∘ fiberToY.left) ⁻¹' {y0}
  let Bset : Set D := ⋃ (v : (complexFiberComponents Y.over (S := B₀) n ξ.obj s₀)) (_ : yOf v ≠ y0), (f.left ∘ fiberToY.left) ⁻¹' {yOf v}
  have hA_cl : IsClosed A :=
    (hyOf_cl v₀).preimage (f.left.continuous.comp fiberToY.left.continuous)
  have hB_cl : IsClosed Bset :=
    isClosed_iUnion_of_finite fun v =>
      isClosed_iUnion_of_finite fun _ =>
        (hyOf_cl v).preimage (f.left.continuous.comp fiberToY.left.continuous)
  have hA_compl : Aᶜ = Bset := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hxv⟩ := hcov x
      have hfx : f.left (fiberToY.left x) = yOf v := hyOf_eq v x hxv
      have hne : yOf v ≠ y0 := fun heq => hx (by show f.left (fiberToY.left x) = y0; rw [hfx, heq])
      exact Set.mem_iUnion₂.mpr ⟨v, hne, hfx⟩
    · intro hx hA
      obtain ⟨v, hne, hfx⟩ := Set.mem_iUnion₂.mp hx
      exact hne (hfx.symm.trans hA)
  have hA_clopen : IsClopen A := ⟨hA_cl, by rw [← isClosed_compl_iff, hA_compl]; exact hB_cl⟩
  have hA_ne : A.Nonempty := ⟨x_init, hyOf_eq v₀ x_init hv₀⟩
  have hA_univ : A = Set.univ := hA_clopen.eq_univ hA_ne
  have hf_const : ∀ x : D, f.left (fiberToY.left x) = y0 := fun x => by
    have : x ∈ A := hA_univ ▸ Set.mem_univ x
    exact this
  -- Transfer constancy to the total source curve of ξ.
  have hf_factor : fiberToY.left = pullback.fst π s₀.left ≫
      (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap (𝟙 S)) := by
    dsimp only [fiberToY, eta, Stack.markedMapPull, s₀]
    let k := pullback.map (pullback.snd Y.structureMap (𝟙 S)) (𝟙 S)
      Y.structureMap (𝟙 S) (pullback.fst Y.structureMap (𝟙 S)) (𝟙 _) (𝟙 S)
      (by simp [pullback.condition]) (by simp)
    change ((ξ.obj.of.obj.pullback (𝟙 S)).map ≫ k) ≫ pullback.fst Y.structureMap (𝟙 S) = _
    dsimp only [k, pullback.map]
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
    have hpm := PrestableMap.pullback_map_fst ξ.obj.of.obj (𝟙 S)
    exact (congrArg (· ≫ pullback.fst Y.structureMap (𝟙 S)) hpm).trans (Category.assoc _ _ _)
  have hfst_iso : IsIso (pullback.fst π s₀.left) :=
    IsPullback.isIso_fst_of_isIso (IsPullback.of_hasPullback π s₀.left)
  have hfξ_const : ∀ x : ξ.obj.of.obj.curve.total,
      f.left ((ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap (𝟙 S)) x) = y0 := by
    intro x
    let z : D := inv (pullback.fst π s₀.left) x
    have hz : pullback.fst π s₀.left z = x := by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
    rw [← hz]
    have hstep : (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap (𝟙 S))
        (pullback.fst π s₀.left z) = fiberToY.left z := by
      rw [hf_factor]
      simp only [Scheme.Hom.comp_apply]
      rfl
    rw [hstep]
    exact hf_const z
  -- Deduce equality of the composed evaluations.
  let y0_pair := (pointEquivClosedPoint B.structureMap).symm
    ⟨y0, mem_closedPoints_iff.mpr (hyOf_cl v₀)⟩
  let y0_pt : B₀ ⟶ B.over := Over.homMk y0_pair.1 y0_pair.2
  have hev : ∀ k : Fin n, degreeEvaluationOver Y n β B₀ k ξ ≫ f = y0_pt := by
    intro k
    apply Over.OverMorphism.ext
    have hek_w : (degreeEvaluationOver Y n β B₀ k ξ).left ≫ Y.structureMap = 𝟙 S :=
      Over.w (degreeEvaluationOver Y n β B₀ k ξ)
    have hcomp_w : ((degreeEvaluationOver Y n β B₀ k ξ ≫ f).left) ≫ B.structureMap = 𝟙 S := by
      change ((degreeEvaluationOver Y n β B₀ k ξ).left ≫ f.left) ≫ B.structureMap = 𝟙 S
      rw [Category.assoc, hbase]
      exact hek_w
    have h1 : (pointEquivClosedPoint B.structureMap)
          ⟨(degreeEvaluationOver Y n β B₀ k ξ ≫ f).left, hcomp_w⟩ =
        (pointEquivClosedPoint B.structureMap) y0_pair := by
      apply Subtype.ext
      rw [pointEquivClosedPoint_apply_coe, pointEquivClosedPoint_apply_coe]
      have h2 := pointEquivClosedPoint_apply_coe B.structureMap y0_pair
      have h3 : (pointEquivClosedPoint B.structureMap) y0_pair =
          ⟨y0, mem_closedPoints_iff.mpr (hyOf_cl v₀)⟩ := Equiv.apply_symm_apply _ _
      rw [h3] at h2
      rw [← h2]
      change f.left ((degreeEvaluationOver Y n β B₀ k ξ).left (IsLocalRing.closedPoint ℂ)) = y0
      rw [HodgeAtoms.degreeEvaluationOver_left Y n β B₀ k ξ, Scheme.Hom.comp_apply]
      exact hfξ_const _
    exact congrArg Subtype.val ((pointEquivClosedPoint B.structureMap).injective h1)
  rw [hev i, hev j]

end HodgeAtoms
