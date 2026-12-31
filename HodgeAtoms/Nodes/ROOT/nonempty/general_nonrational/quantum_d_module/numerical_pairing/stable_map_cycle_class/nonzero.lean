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
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.Functor
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import TauCeti.AlgebraicGeometry.Chow.Pushforward

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory HodgeAtoms
open scoped TensorProduct

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
open gw_invariants.numerical_curve_classes.stable_map_image_cycle (imageCycle fundamentalCycle)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

@[blueprint "stable_map_cycle_class_component_nonzero"]
theorem stableMapCycleClass_component_nonzero
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let T := TopCat.of (ComplexPoint X)
    let chow := (cycleClass (X := X.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl : oneCycleGroup X.left →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass X 1).toAddMonoidHom.comp (rationalize.comp chow)
    let _ : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    let rationalHomology := fun β : Singular.IntegralSingularHomology 2 T =>
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
        (IntegralKronecker.homologyComparison T 2 β)
    let S := Spec (.of ℂ)
    let p := ProjectiveSpace.toBase (Fin 2) S
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : AlgebraicGeometry.IsNoetherian (Over.mk p).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
    ∀ (g : Over.mk p ⟶ X), imageCycle g.left ≠ 0 →
      cl (imageCycle g.left) = rationalHomology
        (stableMapHomologyClass X Unit (fun _ => Point.continuousMap g)) := by
  classical
  letI : AlgebraicGeometry.IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2)
      (Spec (CommRingCat.of ℂ)))).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian
        (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace
        (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) }
  show ∀ (g : Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) ⟶ X),
      imageCycle g.left ≠ 0 →
      ((projectiveCycleClass X 1).toAddMonoidHom.comp
        ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp
          ((cycleClass (X := X.left) (k := 1)).comp
            (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
              fun _ hZ => mem_cyclesOfDimension_iff.mpr
                (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))))) (imageCycle g.left) =
        (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (ComplexPoint X)) 2
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint X)) 2
            (stableMapHomologyClass X Unit (fun _ => Point.continuousMap g)))
  intro g _hg
  let PP : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
  letI : PP.left.Over (Spec (CommRingCat.of ℂ)) := ⟨PP.hom⟩
  have hCurve : PP.left.IsCurveOver ℂ := projectiveLine_isCurveOver
  letI := hCurve
  haveI : AlgebraicGeometry.IsIntegral PP.left := inferInstance
  haveI : ConnectedSpace PP.left := projective_line_connected
  haveI : SmoothOfRelativeDimension 1 PP.hom := projective_space_smooth_relative_dimension 1
  haveI : IsProjective PP.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 PP.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  haveI : LocallyOfFiniteType (PP.left ↘ Spec (CommRingCat.of ℂ)) := inferInstance
  have hDim1 : topologicalKrullDim PP.left = ((1 : ℕ) : WithBot ℕ∞) :=
    AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ
  have hco : Order.coheight (genericPoint PP.left) = 0 :=
    Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
    (genericPoint PP.left)
  have hht : Order.height (genericPoint PP.left) = 1 := by
    rw [hco, hDim1] at hsum
    simpa using hsum
  -- The generic point of `ℙ¹` has height one; let `α = [ξ]` be its cycle.
  have hξ : genericPoint PP.left ∈
      TauCeti.AlgebraicGeometry.Chow.pointsOfDimension PP.left 1 :=
    TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨1, hht, rfl⟩
  let α : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension PP.left 1 :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint PP.left) 1,
      TauCeti.AlgebraicGeometry.Chow.single_mem_cyclesOfDimension hξ 1⟩
  -- Comparison A: the fundamental cycle of `ℙ¹` is the single generic-point cycle.
  have hfund : fundamentalCycle PP.left =
      Function.locallyFinsuppWithin.single (genericPoint PP.left) (1 : ℤ) := by
    ext x
    by_cases hx : x = genericPoint PP.left
    · subst hx
      have hmem : closure ({genericPoint PP.left} : Set PP.left) ∈
          irreducibleComponents PP.left := by
        rw [genericPoint_spec, irreducibleComponents_eq_singleton]
        exact Set.mem_singleton _
      change (if closure ({genericPoint PP.left} : Set PP.left) ∈
            irreducibleComponents PP.left ∧
            Order.height (genericPoint PP.left) = 1 then (1 : ℤ) else 0) =
          Function.locallyFinsuppWithin.single (genericPoint PP.left) (1 : ℤ)
            (genericPoint PP.left)
      rw [Function.locallyFinsuppWithin.single_apply, ite_eq_left rfl, ite_eq_left ⟨hmem, hht⟩]
    · have hnot : ¬ (closure ({x} : Set PP.left) ∈ irreducibleComponents PP.left ∧
          Order.height x = 1) := by
        rintro ⟨hmem, -⟩
        apply hx
        rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hmem
        have hcl : closure ({x} : Set PP.left) =
            closure ({genericPoint PP.left} : Set PP.left) := by
          rw [hmem, genericPoint_spec]
        exact (inseparable_iff_closure_eq.mpr hcl).eq
      change (if closure ({x} : Set PP.left) ∈ irreducibleComponents PP.left ∧
            Order.height x = 1 then (1 : ℤ) else 0) =
          Function.locallyFinsuppWithin.single (genericPoint PP.left) (1 : ℤ) x
      rw [ite_eq_right hnot, Function.locallyFinsuppWithin.single_apply, ite_eq_right hx]
  -- `g` is proper over `ℂ`: it composed with the structure map of `X` is `ℙ¹ → Spec ℂ`.
  letI : g.left.IsOver (Spec (CommRingCat.of ℂ)) := ⟨Over.w g⟩
  haveI : IsProper g.left := by
    haveI : IsProper (g.left ≫ X.hom) :=
      Over.w g ▸ inferInstanceAs (IsProper (PP.left ↘ Spec (CommRingCat.of ℂ)))
    exact IsProper.of_comp g.left X.hom
  -- Comparison A: the image cycle is the pushforward of `α`.
  have hA : (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ g.left α :
        AlgebraicCycle X.left ℤ) =
      (imageCycle g.left : AlgebraicCycle X.left ℤ) := by
    rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap]
    change AlgebraicCycle.map g.left Order.height Order.height
        (Function.locallyFinsuppWithin.single (genericPoint PP.left) (1 : ℤ)) =
      AlgebraicCycle.map g.left Order.height Order.height (fundamentalCycle PP.left)
    rw [hfund]
  -- Comparison B: the cycle class of `α` on `ℙ¹` is the rational fundamental class.
  let e := scalingActionEndpoint (B := PP.left) (0 : Fin 2)
  have hecomp : e.left ≫ ProjectiveSpace.toBase (Fin 2) PP.left = 𝟙 PP.left :=
    Over.w e
  haveI : IsProper (ProjectiveSpace.toBase (Fin 2) PP.left) := inferInstance
  haveI : IsClosedImmersion e.left :=
    AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id e.left hecomp
  haveI : IsProjective (𝟙 PP.left) :=
    ⟨⟨{ ambientDimension := 1, immersion := e.left, immersion_toBase := hecomp }⟩⟩
  have hBir : AlgebraicGeometry.Scheme.BirationalOver (Over.Hom.left (𝟙 PP)) (𝟙 PP.left) :=
    AlgebraicGeometry.Scheme.BirationalOver.refl _
  have hResol := ((Classical.choose_spec rationalEquivalenceAndProperPushforward)
    PP PP 1 (𝟙 PP) 1 (TauCeti.AlgebraicGeometry.Chow.cycleClass α)).2
    PP PP 1 (𝟙 PP) hDim1 α rfl PP (𝟙 PP) hBir
  have hPushId : TauCeti.AlgebraicGeometry.Chow.cyclesPushforward (Over.Hom.left (𝟙 PP)) α = α := by
    change TauCeti.AlgebraicGeometry.Chow.cyclesPushforward (𝟙 PP.left) α = α
    letI : AlgebraicGeometry.Scheme.Hom.IsOver (𝟙 PP.left) (Spec (CommRingCat.of ℂ)) :=
      ⟨Category.id_comp _⟩
    rw [← TauCeti.AlgebraicGeometry.Chow.cyclesMap_eq_cyclesPushforward ℂ,
      TauCeti.AlgebraicGeometry.Chow.cyclesMap_id]
    simp only [AddMonoidHom.id_apply]
  rw [hPushId] at hResol
  have hB : projectiveCycleClass PP ((1 : ℕ) : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass α) =
      rationalFundamentalClass 1 PP := by
    rw [projectiveCycleClass_ofNat]
    refine hResol.trans ?_
    rw [resolvedCycleCandidate_single PP 1 PP (𝟙 PP) inferInstance inferInstance hDim1
      PP (𝟙 PP) inferInstance hBir]
    have hid : TopCat.ofHom (Point.continuousMap (𝟙 PP)) =
        𝟙 (TopCat.of (ComplexPoint PP)) := by
      ext x
      exact rfl
    simp only [Category.id_comp, hid, AlgebraicTopology.Singular.homologyMap_id,
      LinearMap.id_apply]
  -- Comparison C: the rational image of the stable-map class is the pushforward
  -- of the rational fundamental class of `ℙ¹`.
  obtain ⟨c, hcLocal, hcEq⟩ :=
    stableMapHomologyClass_exists_fundamental X Unit (fun _ => Point.continuousMap g)
  have hcId := (analytic_manifold_orientation_fundamental_class 1 PP).2.2.2.unique hcLocal
    (Classical.choose_spec (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class 1 PP).2.2.2))
  have hC : (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint X)) 2
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint X)) 2
          (stableMapHomologyClass X Unit (fun _ => Point.continuousMap g))) =
      AlgebraicTopology.Singular.homologyMap ℚ 2 (complexAnalytification.map g)
        (rationalFundamentalClass 1 PP) := by
    rw [hcEq, Fintype.sum_unique]
    have hnat := IntegralKronecker.homologyComparison_naturality 2
      (TopCat.ofHom (Point.continuousMap g))
      ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint PP)) 2).symm c)
    rw [IntegralKronecker.integralHomologyMap_def] at hnat
    rw [hnat, AddEquiv.apply_symm_apply]
    have hcoeff := (generalChainCoefficientChange.2.1
      (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.2.2.1
      (TopCat.of (ComplexPoint PP)) (TopCat.of (ComplexPoint X))
      (TopCat.ofHom (Point.continuousMap g)) 2 c
    rw [hcoeff, hcId, rationalFundamentalClass_eq_analytic_orientation]
    exact rfl
  -- Assemble: push the Chow class of `α` forward along `g` and compare.
  have hIncl : AddSubgroup.inclusion (show oneCycleGroup X.left ≤
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)) (imageCycle g.left) =
      TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ g.left α :=
    Subtype.ext hA.symm
  have hPush := projectiveCycleClass_proper_pushforward PP X g 1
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
        (imageCycle g.left) =
      projectiveCycleClass X ((1 : ℕ) : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ g.left α)) := by
    simp only [AddMonoidHom.comp_apply]
    rw [hIncl]
    exact rfl
  refine step1.trans (hPush.trans ?_)
  simp only [Nat.cast_one] at hB
  exact (congrArg (AlgebraicTopology.Singular.homologyMap ℚ 2
    (complexAnalytification.map g)) hB).trans hC.symm

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
