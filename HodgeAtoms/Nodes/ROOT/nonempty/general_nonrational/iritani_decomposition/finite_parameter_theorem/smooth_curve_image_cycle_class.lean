module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Instances.ENat
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.Functor
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
public import HodgeConjecture.Mathlib.Topology.KrullDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.CategoryTheory.Comma.Over.Basic

public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory HodgeAtoms
open scoped TensorProduct Manifold ContDiff

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle (imageCycle fundamentalCycle)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

/-- The rational cycle class of the image cycle of a smooth connected projective
curve equals the rationalization of the pushed-forward oriented fundamental
class, with `cl` and the rationalization exactly as in `numericalPairing`. -/
@[blueprint "smooth_curve_image_cycle_class"]
theorem smoothCurveImageCycleClass
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))] :
    let T := TopCat.of (ComplexPoint X)
    let chow := (cycleClass (X := X.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl : oneCycleGroup X.left →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass X 1).toAddMonoidHom.comp (rationalize.comp chow)
    let rationalHomology := fun β : Singular.IntegralSingularHomology 2 T =>
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
        (IntegralKronecker.homologyComparison T 2 β)
    ∀ (C : Over (Spec (CommRingCat.of ℂ))) [ConnectedSpace C.left]
        [SmoothOfRelativeDimension 1 C.hom]
        [IsProjective C.hom] [AlgebraicGeometry.IsNoetherian C.left]
        (f : C ⟶ X)
        (c : Homology ℤ (TopCat.of (ComplexPoint C)) 2)
        (hc : ∀ (x : ComplexPoint C) (φ₀ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
          φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
          ∀ hx : x ∈ φ₀.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
              chartLocalClass 1 φ₀ x hx),
      cl (imageCycle f.left) = rationalHomology
        (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)) := by
  dsimp only
  intro C _connected _smooth _projective _hNoeth f c hc
  classical
  haveI : AlgebraicGeometry.Smooth C.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := 1) C.hom
  haveI : AlgebraicGeometry.IsReduced C.left := isReduced_of_smooth C.hom
  haveI : IrreducibleSpace C.left := irreducibleSpace_of_smooth_connectedSpace C.hom
  haveI : AlgebraicGeometry.IsIntegral C.left :=
    AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced C.left
  have hcurve : Order.krullDim (C.left : Type) = (1 : WithBot ℕ∞) := by
    simpa using AlgebraicGeometry.SmoothOfRelativeDimension.orderKrullDim_eq_complex
      (f := C.hom) (d := 1)
  have hTopEq : topologicalKrullDim C.left = 1 := by
    rw [topologicalKrullDim_eq_krullDim, hcurve]
  haveI : C.left.IsCurveOver ℂ :=
    AlgebraicGeometry.Scheme.isCurveOver_iff.mpr
      ⟨inferInstanceAs (AlgebraicGeometry.IsIntegral C.left),
        inferInstanceAs (AlgebraicGeometry.IsProper C.hom), hTopEq⟩
  haveI : LocallyOfFiniteType (C.left ↘ Spec (CommRingCat.of ℂ)) := inferInstance
  have hDim1 : topologicalKrullDim C.left = ((1 : ℕ) : WithBot ℕ∞) :=
    AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ
  have hco : Order.coheight (genericPoint C.left) = 0 :=
    Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
    (genericPoint C.left)
  have hht : Order.height (genericPoint C.left) = 1 := by
    rw [hco, hDim1] at hsum
    simpa using hsum
  have hξ : genericPoint C.left ∈
      TauCeti.AlgebraicGeometry.Chow.pointsOfDimension C.left 1 :=
    TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨1, hht, rfl⟩
  let α : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension C.left 1 :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint C.left) 1,
      TauCeti.AlgebraicGeometry.Chow.single_mem_cyclesOfDimension hξ 1⟩
  have hfund : fundamentalCycle C.left =
      Function.locallyFinsuppWithin.single (genericPoint C.left) (1 : ℤ) := by
    ext x
    by_cases hx : x = genericPoint C.left
    · subst hx
      have hmem : closure ({genericPoint C.left} : Set C.left) ∈
          irreducibleComponents C.left := by
        rw [genericPoint_spec, irreducibleComponents_eq_singleton]
        exact Set.mem_singleton _
      change (if closure ({genericPoint C.left} : Set C.left) ∈
            irreducibleComponents C.left ∧
            Order.height (genericPoint C.left) = 1 then (1 : ℤ) else 0) =
          Function.locallyFinsuppWithin.single (genericPoint C.left) (1 : ℤ)
            (genericPoint C.left)
      rw [Function.locallyFinsuppWithin.single_apply, ite_eq_left rfl, ite_eq_left ⟨hmem, hht⟩]
    · have hnot : ¬ (closure ({x} : Set C.left) ∈ irreducibleComponents C.left ∧
          Order.height x = 1) := by
        rintro ⟨hmem, -⟩
        apply hx
        rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hmem
        have hcl : closure ({x} : Set C.left) =
            closure ({genericPoint C.left} : Set C.left) := by
          rw [hmem, genericPoint_spec]
        exact (inseparable_iff_closure_eq.mpr hcl).eq
      change (if closure ({x} : Set C.left) ∈ irreducibleComponents C.left ∧
            Order.height x = 1 then (1 : ℤ) else 0) =
          Function.locallyFinsuppWithin.single (genericPoint C.left) (1 : ℤ) x
      rw [ite_eq_right hnot, Function.locallyFinsuppWithin.single_apply, ite_eq_right hx]
  -- `f` is proper over `ℂ`.
  letI : f.left.IsOver (Spec (CommRingCat.of ℂ)) := ⟨Over.w f⟩
  haveI : IsProper f.left := by
    haveI : IsProper (f.left ≫ X.hom) :=
      Over.w f ▸ inferInstanceAs (IsProper (C.left ↘ Spec (CommRingCat.of ℂ)))
    exact IsProper.of_comp f.left X.hom
  -- The image cycle is the pushforward of `α`.
  have hA : (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ f.left α :
        AlgebraicCycle X.left ℤ) =
      (imageCycle f.left : AlgebraicCycle X.left ℤ) := by
    rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap]
    change AlgebraicCycle.map f.left Order.height Order.height
        (Function.locallyFinsuppWithin.single (genericPoint C.left) (1 : ℤ)) =
      AlgebraicCycle.map f.left Order.height Order.height (fundamentalCycle C.left)
    rw [hfund]
  -- The cycle class of `α` on `C` is the rational fundamental class.
  let e := scalingActionEndpoint (B := C.left) (0 : Fin 2)
  have hecomp : e.left ≫ ProjectiveSpace.toBase (Fin 2) C.left = 𝟙 C.left :=
    Over.w e
  haveI : IsProper (ProjectiveSpace.toBase (Fin 2) C.left) := inferInstance
  haveI : IsClosedImmersion e.left :=
    AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id e.left hecomp
  haveI : IsProjective (𝟙 C.left) :=
    ⟨⟨{ ambientDimension := 1, immersion := e.left, immersion_toBase := hecomp }⟩⟩
  have hBir : AlgebraicGeometry.Scheme.BirationalOver (Over.Hom.left (𝟙 C)) (𝟙 C.left) :=
    AlgebraicGeometry.Scheme.BirationalOver.refl _
  have hResol := ((Classical.choose_spec rationalEquivalenceAndProperPushforward)
    C C 1 (𝟙 C) 1 (TauCeti.AlgebraicGeometry.Chow.cycleClass α)).2
    C C 1 (𝟙 C) hDim1 α rfl C (𝟙 C) hBir
  have hPushId : TauCeti.AlgebraicGeometry.Chow.cyclesPushforward (Over.Hom.left (𝟙 C)) α = α := by
    change TauCeti.AlgebraicGeometry.Chow.cyclesPushforward (𝟙 C.left) α = α
    letI : AlgebraicGeometry.Scheme.Hom.IsOver (𝟙 C.left) (Spec (CommRingCat.of ℂ)) :=
      ⟨Category.id_comp _⟩
    rw [← TauCeti.AlgebraicGeometry.Chow.cyclesMap_eq_cyclesPushforward ℂ,
      TauCeti.AlgebraicGeometry.Chow.cyclesMap_id]
    simp only [AddMonoidHom.id_apply]
  rw [hPushId] at hResol
  have hB : projectiveCycleClass C ((1 : ℕ) : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass α) =
      rationalFundamentalClass 1 C := by
    rw [projectiveCycleClass_ofNat]
    refine hResol.trans ?_
    rw [resolvedCycleCandidate_single C 1 C (𝟙 C) inferInstance inferInstance hDim1
      C (𝟙 C) inferInstance hBir]
    have hid : TopCat.ofHom (Point.continuousMap (𝟙 C)) =
        𝟙 (TopCat.of (ComplexPoint C)) := by
      ext x
      exact rfl
    simp only [Category.id_comp, hid, AlgebraicTopology.Singular.homologyMap_id,
      LinearMap.id_apply]
  -- The rationalization of the pushed integral class is the pushforward of the
  -- rational fundamental class of `C`.
  have hcId : c = Classical.choose (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class 1 C).2.2.2) :=
    (analytic_manifold_orientation_fundamental_class 1 C).2.2.2.unique hc
      (Classical.choose_spec (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class 1 C).2.2.2))
  have hC : (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint X)) 2
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint X)) 2
          (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c))) =
      AlgebraicTopology.Singular.homologyMap ℚ 2 (complexAnalytification.map f)
        (rationalFundamentalClass 1 C) := by
    have hnat := IntegralKronecker.homologyComparison_naturality 2
      (TopCat.ofHom (Point.continuousMap f))
      ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)
    rw [hnat, AddEquiv.apply_symm_apply]
    have hcoeff := (generalChainCoefficientChange.2.1
      (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.2.2.1
      (TopCat.of (ComplexPoint C)) (TopCat.of (ComplexPoint X))
      (TopCat.ofHom (Point.continuousMap f)) 2 c
    rw [hcoeff, hcId, rationalFundamentalClass_eq_analytic_orientation]
    exact rfl
  -- Assemble: push the Chow class of `α` forward along `f` and compare.
  have hIncl : AddSubgroup.inclusion (show oneCycleGroup X.left ≤
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)) (imageCycle f.left) =
      TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ f.left α :=
    Subtype.ext hA.symm
  have hPush := projectiveCycleClass_proper_pushforward C X f 1
    ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass α)
  rw [TensorProduct.map_tmul] at hPush
  simp only [LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap,
    HodgeAtoms.Chow.ChowGroup.map_cycleClass] at hPush
  have step1 : ((projectiveCycleClass X 1).toAddMonoidHom.comp
        ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp
          ((cycleClass (X := X.left) (k := 1)).comp
            (AddSubgroup.inclusion (show oneCycleGroup X.left ≤
              TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 1 from
              fun _ hZ => mem_cyclesOfDimension_iff.mpr
                (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩))))))
        (imageCycle f.left) =
      projectiveCycleClass X ((1 : ℕ) : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ f.left α)) := by
    simp only [AddMonoidHom.comp_apply]
    rw [hIncl]
    exact rfl
  refine step1.trans (hPush.trans ?_)
  simp only [Nat.cast_one] at hB
  exact (congrArg (AlgebraicTopology.Singular.homologyMap ℚ 2
    (complexAnalytification.map f)) hB).trans hC.symm

end HodgeAtoms
