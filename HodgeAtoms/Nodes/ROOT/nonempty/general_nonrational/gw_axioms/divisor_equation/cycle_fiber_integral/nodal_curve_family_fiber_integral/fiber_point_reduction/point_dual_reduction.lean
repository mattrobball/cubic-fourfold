module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
public import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.projective_fiber_product_over_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.cap_on_singular
import HodgeAtoms.Nodes.«def».chow.proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_chern_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_chern_cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.proper_pushforward_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_pullback_tauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.smooth_cap_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.fibre_constancy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.lam_linearity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity

@[expose] public noncomputable section


open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack

/-- Point-duality with scalar 1: when `e^* α = θ`, the family pairing equals the fibre pairing
of `p₁^* D`. -/
@[blueprint "nodal_curve_point_dual_reduction"]
theorem nodalCurve_pointDualReduction
    (Y Z W : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    (p₁ : W ⟶ Y) (p₂ : W ⟶ Z)
    (n d : ℕ)
    (T : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [SmoothOfRelativeDimension d T.hom]
    [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    (eta : (markedMapSlicePseudofunctor Y.hom n).obj ⟨op T⟩)
    (e : T ⟶ Z)
    (φ : Over.mk (eta.of.obj.curve.toBase ≫ T.hom) ⟶ W)
    (hφ₂ : φ ≫ p₂ = Over.homMk eta.of.obj.curve.toBase rfl ≫ e)
    (t₀ : Spec (.of ℂ) ⟶ T.left) (ht₀ : t₀ ≫ T.hom = 𝟙 _)
    (θ : (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * d))
    (hunit : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) (2 * d) θ
      (projectiveCycleClass T (d : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))) = 1)
    (hspan : ∀ γ : (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d),
      γ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) (2 * d) γ
        (projectiveCycleClass T (d : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))) • θ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y)
    let TZ : TopCat.{0} := TopCat.of (ComplexPoint Z)
    let TW : TopCat.{0} := TopCat.of (ComplexPoint W)
    let p₁Top : TW ⟶ TY := complexAnalytification.map p₁
    let p₂Top : TW ⟶ TZ := complexAnalytification.map p₂
    let C : Over (Spec (.of ℂ)) := Over.mk (eta.of.obj.curve.toBase ≫ T.hom)
    let π : C ⟶ T := Over.homMk eta.of.obj.curve.toBase rfl
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
    letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType T.hom)
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Z.hom)
    letI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType W.hom)
    letI : PrestableFamily π.left := eta.of.obj.curve.prestableFamily
    letI : IsProper π.left := inferInstance
    letI : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (π.left ≫ T.hom))
    letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
    letI : π.left.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    letI : SyntomicOfRelativeDimension 1 π.left := PrestableFamily.syntomic π.left
    letI : Flat π.left := inferInstance
    letI : PureRelativeDimension 1 π.left := inferInstance
    letI : e.left.IsOver (Spec (.of ℂ)) := ⟨Over.w e⟩
    letI : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
    letI : IsProper e.left := by
      have : IsProper (e.left ≫ Z.hom) := by rw [Over.w e]; exact inferInstance
      exact IsProper.of_comp e.left Z.hom
    letI : IsProper φ.left := by
      have : IsProper (φ.left ≫ W.hom) := by
        rw [Over.w φ]; exact inferInstanceAs (IsProper (π.left ≫ T.hom))
      exact IsProper.of_comp φ.left W.hom
    let tFund : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left (d : ℤ)) :=
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))
    letI : IsClosedImmersion t₀ := isClosedImmersion_of_comp_eq_id T.hom t₀ ht₀
    let tPt : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left ((0 : ℕ) : ℤ)) :=
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ))
    ∀ (D : TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (α : TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)),
      (TopCat.singularCohomologyMap (complexAnalytification.map e) (2 * d) α = θ) →
      mixedKroneckerPairing ℂ TW (2 * (d + 1))
          ((ordinaryCohomologyPullback ℂ p₁Top.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D) *
            ordinaryCohomologyPullback ℂ p₂Top.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
                (2 * d) α)) (2 * (d + 1)))
          (projectiveCycleClass W ((d + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tFund))) =
        mixedKroneckerPairing ℂ TW 2
          (ordinaryCohomologyPullback ℂ p₁Top.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D) 2)
          (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt))) := by
  intro TY TZ TW p₁Top p₂Top C π tFund tPt D α hα
  let Dp := ordinaryCohomologyPullback ℂ p₁Top.hom
    (DirectSum.lof ℂ ℕ
      (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D)
  let αp := ordinaryCohomologyPullback ℂ p₂Top.hom
    (DirectSum.lof ℂ ℕ
      (fun r => ↥(TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * d) α)
  let D₁ := TopCat.singularCohomologyMap p₁Top 2 D
  let α₁ := TopCat.singularCohomologyMap p₂Top (2 * d) α
  have hD : Dp = DirectSum.lof ℂ ℕ
      (fun r => ↥(TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D₁ := by
    have h := congrArg (fun m => m (DirectSum.lof ℂ ℕ
      (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D))
      (ordinaryCohomologyPullback_toLinearMap ℂ p₁Top)
    exact h.trans (DirectSum.lmap_lof _ _ _)
  have hαp : αp = DirectSum.lof ℂ ℕ
      (fun r => ↥(TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * d) α₁ := by
    have h := congrArg (fun m => m (DirectSum.lof ℂ ℕ
      (fun r => ↥(TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * d) α))
      (ordinaryCohomologyPullback_toLinearMap ℂ p₂Top)
    exact h.trans (DirectSum.lmap_lof _ _ _)
  have hdeg : 2 + 2 * d = 2 * (d + 1) := by ring
  have cupCast {n n' : ℕ} (hn : n = n')
      {a : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2}
      {b : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)}
      (h : 2 + 2 * d = n) (h' : 2 + 2 * d = n') :
      hn ▸ TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom 2 (2 * d) n h a b =
        TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom 2 (2 * d) n' h' a b := by
    cases hn
    rfl
  -- The product in the graded cohomology ring is the cup of the pulled-back classes.
  have hcup : (Dp * αp) (2 * (d + 1)) =
      TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
        (MonoidalCategory.leftUnitor _).hom 2 (2 * d) (2 * (d + 1)) hdeg D₁ α₁ := by
    rw [show Dp = _ from hD, show αp = _ from hαp]
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of, DirectSum.of_apply]
    rw [dite_eq_left hdeg]
    change hdeg ▸ TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
        (MonoidalCategory.leftUnitor _).hom 2 (2 * d) (2 + 2 * d) rfl D₁ α₁ = _
    exact cupCast hdeg rfl hdeg
  -- Instances for the base and the graph construction.
  letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
  letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
  letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
  letI : PrestableFamily π.left := eta.of.obj.curve.prestableFamily
  letI : IsProper π.left := inferInstance
  letI : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (π.left ≫ T.hom))
  letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
  letI : π.left.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  letI : SyntomicOfRelativeDimension 1 π.left := PrestableFamily.syntomic π.left
  letI : Flat π.left := inferInstance
  letI : PureRelativeDimension 1 π.left := inferInstance
  letI : e.left.IsOver (Spec (.of ℂ)) := ⟨Over.w e⟩
  letI : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
  letI : IsProper e.left := by
    have : IsProper (e.left ≫ Z.hom) := by rw [Over.w e]; exact inferInstance
    exact IsProper.of_comp e.left Z.hom
  letI : IsProper φ.left := by
    have : IsProper (φ.left ≫ W.hom) := by
      rw [Over.w φ]; exact inferInstanceAs (IsProper (π.left ≫ T.hom))
    exact IsProper.of_comp φ.left W.hom
  letI : IsClosedImmersion t₀ := isClosedImmersion_of_comp_eq_id T.hom t₀ ht₀
  haveI : LocallyOfFiniteType T.hom :=
    inferInstanceAs (LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)))
  haveI : LocallyOfFiniteType Z.hom := inferInstance
  haveI : LocallyOfFiniteType W.hom := inferInstance
  haveI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType T.hom)
  haveI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Z.hom)
  haveI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType W.hom)
  haveI : Smooth T.hom := SmoothOfRelativeDimension.smooth d T.hom
  haveI : IsSeparated T.hom := inferInstance
  haveI : (Spec (.of ℂ)).IsSeparated := inferInstance
  have hSepT : T.left.IsSeparated :=
    AlgebraicGeometry.Scheme.IsSeparated.of_isSeparated T.hom
  haveI : T2Space (ComplexPoint T) := HodgeAtoms.separated_analytic_points_t2 T
  haveI : SecondCountableTopology (ComplexPoint T) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable T
  -- Projective intermediate graph G = W ×_Z T.
  let G : Over (Spec (.of ℂ)) := Over.mk (pullback.fst p₂.left e.left ≫ W.hom)
  let a : G ⟶ W := Over.homMk (pullback.fst p₂.left e.left) rfl
  let b : G ⟶ T := Over.homMk (pullback.snd p₂.left e.left) (by
    show pullback.snd p₂.left e.left ≫ T.hom = pullback.fst p₂.left e.left ≫ W.hom
    rw [← Over.w e, ← Over.w p₂, ← Category.assoc, ← pullback.condition, Category.assoc])
  haveI : IsSeparated Z.hom := inferInstance
  haveI : IsProjective (p₂.left ≫ Z.hom) := by rw [Over.w p₂]; infer_instance
  haveI : IsProjective (e.left ≫ Z.hom) := by rw [Over.w e]; infer_instance
  haveI : IsProjective G.hom := by
    have h := HodgeAtoms.projectiveFiberProductOverSeparated Z.hom p₂.left e.left
    rwa [show pullback.fst p₂.left e.left ≫ p₂.left ≫ Z.hom = G.hom from by
      show _ = pullback.fst p₂.left e.left ≫ W.hom
      rw [Over.w p₂]] at h
  haveI : AlgebraicGeometry.IsNoetherian G.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective G
  haveI : IsLocallyNoetherian G.left := inferInstance
  haveI : LocallyOfFiniteType (G.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType G.hom)
  haveI : IsProper (pullback.fst p₂.left e.left) := by
    have hpb : IsPullback (pullback.fst p₂.left e.left) (pullback.snd p₂.left e.left)
        p₂.left e.left := IsPullback.of_hasPullback _ _
    exact MorphismProperty.of_isPullback hpb.flip inferInstance
  haveI : IsProper a.left := by
    change IsProper (pullback.fst p₂.left e.left)
    infer_instance
  haveI : IsProper p₂.left := by
    have h : IsProper (p₂.left ≫ Z.hom) := by rw [Over.w p₂]; infer_instance
    exact IsProper.comp_iff.mp h
  haveI : IsProper b.left := by
    change IsProper (pullback.snd p₂.left e.left)
    have hpb : IsPullback (pullback.fst p₂.left e.left) (pullback.snd p₂.left e.left)
        p₂.left e.left := IsPullback.of_hasPullback _ _
    exact MorphismProperty.of_isPullback hpb inferInstance
  -- Lift u : C ⟶ G of (φ, π).
  have hφπ : φ.left ≫ p₂.left = π.left ≫ e.left := by
    have h' := congrArg (fun f : C ⟶ Z => f.left) hφ₂
    simpa [π] using h'
  let u : C ⟶ G := Over.homMk (pullback.lift φ.left π.left hφπ) (by
    show pullback.lift φ.left π.left hφπ ≫ pullback.fst p₂.left e.left ≫ W.hom = C.hom
    rw [← Category.assoc, pullback.lift_fst, Over.w φ])
  have hu_left : u.left = pullback.lift φ.left π.left hφπ := Over.homMk_left ..
  have hπ_eq : u.left ≫ b.left = π.left := by
    show pullback.lift φ.left π.left hφπ ≫ pullback.snd p₂.left e.left = π.left
    exact pullback.lift_snd ..
  haveI : IsProper (u.left ≫ b.left) := by rw [hπ_eq]; infer_instance
  haveI : IsProper u.left := IsProper.of_comp u.left b.left
  have hφua : φ = u ≫ a := by
    have hleft : (u ≫ a).left = φ.left := by
      show pullback.lift φ.left π.left hφπ ≫ pullback.fst p₂.left e.left = φ.left
      exact pullback.lift_fst ..
    exact Over.OverMorphism.ext hleft.symm
  have hab : a ≫ p₂ = b ≫ e := by
    have hleft : (a ≫ p₂).left = (b ≫ e).left := by
      simp only [Over.comp_left, Over.homMk_left]
      exact pullback.condition
    exact Over.OverMorphism.ext hleft
  -- The ample line bundle and the nonzero top Chern pairing.
  obtain ⟨L, hL, hNne_raw⟩ :=
    HodgeAtoms.Stack.exists_ample_topChern_pairing_ne_zero T d hSepT θ hspan
  let TT : TopCat.{0} := TopCat.of (ComplexPoint T)
  let P : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass T hSepT L
  let hC : TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    rationalToComplexCohomology TT 2 P
  let hPow : TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d) :=
    (HodgeAtoms.singularCohomologyCupPower TT hC).1 d
  let γ : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left (d : ℤ) :=
    TauCeti.AlgebraicGeometry.Chow.cycleClass
      (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))
  have hpow_expr : tFund = (1 : ℚ) ⊗ₜ[ℤ] γ := rfl
  let Ncoef : ℂ := mixedKroneckerPairing ℂ TT (2 * d) hPow
    (projectiveCycleClass T (d : ℤ) tFund)
  have hNne : Ncoef ≠ 0 := by
    dsimp only [Ncoef, hPow, hC, P, TT]
    simpa [tFund, γ] using hNne_raw
  have hspan_hPow : hPow = Ncoef • θ := by
    simpa [Ncoef] using hspan hPow
  -- Transfer the pullback condition to the graph.
  let TG := TopCat.of (ComplexPoint G)
  let af : TG ⟶ TW := TopCat.ofHom (Point.continuousMap a)
  let bf : TG ⟶ TT := TopCat.ofHom (Point.continuousMap b)
  let ef : TT ⟶ TZ := TopCat.ofHom (Point.continuousMap e)
  let p₂f : TW ⟶ TZ := TopCat.ofHom (Point.continuousMap p₂)
  have hmap_eq : af ≫ p₂f = bf ≫ ef := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    show Point.map p₂ (Point.map a z) = Point.map e (Point.map b z)
    rw [← Point.map_comp_apply, ← Point.map_comp_apply, hab]
  let A : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d) :=
    Ncoef • α₁
  have hA : TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * d) A =
      TopCat.singularCohomologyMap (complexAnalytification.map b) (2 * d) hPow := by
    rw [show A = Ncoef • α₁ from rfl]
    have hsm : (ConcreteCategory.hom
        (TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * d)))
        (Ncoef • α₁) = Ncoef • (ConcreteCategory.hom
        (TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * d))) α₁ :=
      LinearMap.map_smul _ Ncoef α₁
    rw [hsm]
    suffices h : TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * d) α₁ =
        TopCat.singularCohomologyMap (complexAnalytification.map b) (2 * d) θ by
      rw [h, hspan_hPow]
      have hsm2 : (ConcreteCategory.hom
          (TopCat.singularCohomologyMap (complexAnalytification.map b) (2 * d)))
          (Ncoef • θ) = Ncoef • (ConcreteCategory.hom
          (TopCat.singularCohomologyMap (complexAnalytification.map b) (2 * d))) θ :=
        LinearMap.map_smul _ Ncoef θ
      rw [hsm2]
    have h1 : TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * d) α₁ =
        TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * d)
          (TopCat.singularCohomologyMap (complexAnalytification.map p₂) (2 * d) α) := rfl
    rw [h1, ← HodgeAtoms.Stack.singularCohomologyMap_comp_apply
      (complexAnalytification.map a) (complexAnalytification.map p₂) (2 * d) α]
    have hcomp : complexAnalytification.map a ≫ complexAnalytification.map p₂ =
        complexAnalytification.map b ≫ complexAnalytification.map e := by
      apply TopCat.hom_ext; apply ContinuousMap.ext; intro z
      exact congrArg (fun f => Point.map f z) hab
    rw [hcomp, HodgeAtoms.Stack.singularCohomologyMap_comp_apply
      (complexAnalytification.map b) (complexAnalytification.map e) (2 * d) α]
    have heq : TopCat.singularCohomologyMap (complexAnalytification.map e) (2 * d) α = θ := hα
    rw [heq]
  -- The casts between the degree conventions used by the helpers.
  have cast_self : ∀ {a : ℤ} (h : a = a) (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) h) x = x := by
    intro a h x
    rw [Subsingleton.elim h rfl]
    rfl
  have cast_selfG : ∀ {a : ℤ} (h : a = a)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h) x = x := by
    intro a h x
    rw [Subsingleton.elim h rfl]
    rfl
  have cast_flat : ∀ {V X : Scheme.{0}} [V.Over (Spec (.of ℂ))] [X.Over (Spec (.of ℂ))]
      [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
      [IsLocallyNoetherian V] [IsLocallyNoetherian X]
      (f : V ⟶ X) [f.IsOver (Spec (.of ℂ))] [Flat f] [LocallyOfFiniteType f] (r : ℕ)
      [TauCeti.AlgebraicGeometry.PureRelativeDimension r f]
      {a b : ℤ} (h : a = b) (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup X a)
      (hr : a + (r : ℤ) = b + (r : ℤ)),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup V) hr)
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ f r x) =
        HodgeAtoms.Chow.ChowGroup.flatPullback ℂ f r
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup X) h) x) := by
    intro V X _ _ _ _ _ _ f _ _ _ r _ a b h x hr
    subst h
    rw [Subsingleton.elim hr rfl]
    rfl
  have cast_mapW : ∀ {ka kb : ℤ} (h : ka = kb)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left ka),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left) h)
          (HodgeAtoms.Chow.ChowGroup.map ℂ a.left x) =
        HodgeAtoms.Chow.ChowGroup.map ℂ a.left
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h) x) := by
    intro ka kb h x
    subst h
    rfl
  -- The fundamental cycle of T in the degree used by `flatPullback_chernCapPow`.
  have h0d : (d : ℤ) = (0 : ℤ) + (d : ℤ) := by omega
  let γ0 : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left ((0 : ℤ) + (d : ℤ)) :=
    Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) h0d) γ
  let z : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0 :=
    HodgeAtoms.ChernOperators.chernCapPow ℂ L.obj d 0 γ0
  -- Rewrite via S2 and S3 to `lam(z)`.
  -- Define y in the degree expected by `capOnSingular`.
  have hdegGC1 : (d : ℤ) + 1 = (1 : ℤ) + (d : ℤ) := by omega
  let yC : TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left ((d : ℤ) + 1) :=
    HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 γ
  let yC' : TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left ((1 : ℤ) + (d : ℤ)) :=
    Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) hdegGC1) yC
  let y1 : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left ((1 : ℤ) + (d : ℤ)) :=
    HodgeAtoms.Chow.ChowGroup.map ℂ u.left yC'
  have hNat1 : (1 : ℤ) + (d : ℤ) = (((1 + d : ℕ)) : ℤ) := by push_cast; omega
  let yS4 : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left (((1 + d : ℕ)) : ℤ) :=
    Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hNat1) y1
  -- S4: cap-on-singular on the graph.
  have hS4 := HodgeAtoms.Stack.capOnSingular T W G d
    (a := a) (b := b) (hSepT := hSepT) (L := L)
    (D1 := D₁) (A := A) (y := yS4) hA
  -- simplify the right-hand side of S4 through S3 and S2.
  let hRev : (((1 + d : ℕ)) : ℤ) = (1 : ℤ) + (d : ℤ) := by push_cast; omega
  let hS3_input : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left (((1 + d : ℕ)) : ℤ) :=
    Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hRev) yS4
  have hS3_input_eq : hS3_input = y1 := by
    have hcomp : Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hRev)
        (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hNat1) y1) =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left)
          (hNat1.trans hRev)) y1 := by
      cases hNat1
      rfl
    exact hcomp.trans (cast_selfG (hNat1.trans hRev) y1)
  -- prepare bundle isomorphism along u ≫ b = π.
  let eL : (AlgebraicGeometry.Scheme.Modules.pullback u.left).obj
        ((AlgebraicGeometry.Scheme.Modules.pullback b.left).obj L.obj) ≅
      (AlgebraicGeometry.Scheme.Modules.pullback π.left).obj L.obj :=
    (AlgebraicGeometry.Scheme.Modules.pullbackComp u.left b.left).app L.obj ≪≫
      (AlgebraicGeometry.Scheme.Modules.pullbackCongr hπ_eq).app L.obj
  have hS3 := HodgeAtoms.Stack.properPushforward_chernCapPow (k := ℂ) (p := u.left)
      ((AlgebraicGeometry.Scheme.Modules.pullback b.left).obj L.obj) d 1 yC'
  -- elementary casts on Chow groups and pairings
  have mk_cast_T : ∀ {n m : ℕ} (h : n = m)
      (a : TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
      (z : AlgebraicTopology.Singular.Homology ℚ TT n),
      mixedKroneckerPairing ℂ TT m
          (Eq.mp (congrArg (fun t => ↥(TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) t)) h) a)
          (Eq.mp (congrArg (fun t => ↥(AlgebraicTopology.Singular.Homology ℚ TT t)) h) z) =
        mixedKroneckerPairing ℂ TT n a z := by
    intro n m h a z
    cases h
    rfl
  let HcycT : ℕ → Type := fun t =>
    ↥(show ModuleCat ℚ from
      match ((t : ℕ) : ℤ) with
      | .ofNat r => AlgebraicTopology.Singular.Homology ℚ TT (2 * r)
      | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))
  let HcycW : ℕ → Type := fun t =>
    ↥(show ModuleCat ℚ from
      match ((t : ℕ) : ℤ) with
      | .ofNat r => AlgebraicTopology.Singular.Homology ℚ TW (2 * r)
      | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))
  have pc_cast_T : ∀ {n m : ℕ} (h : n = m)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left ((n : ℕ) : ℤ)),
      Eq.mp (congrArg HcycT h)
          (projectiveCycleClass T ((n : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] x)) =
        projectiveCycleClass T ((m : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left)
            (by exact_mod_cast h)) x)) := by
    intro n m h x
    cases h
    have hp : ∀ (p : ((n : ℕ) : ℤ) = ((n : ℕ) : ℤ)),
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) p) x = x := by
      intro p
      rw [Subsingleton.elim p rfl]
      rfl
    rw [hp]
    · dsimp only [HcycT]
      rfl
    · rfl
  have pc_cast_W : ∀ {n m : ℕ} (h : n = m)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left ((n : ℕ) : ℤ)),
      Eq.mp (congrArg HcycW h)
          (projectiveCycleClass W ((n : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] x)) =
        projectiveCycleClass W ((m : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left)
            (by exact_mod_cast h)) x)) := by
    intro n m h x
    cases h
    have hp : ∀ (p : ((n : ℕ) : ℤ) = ((n : ℕ) : ℤ)),
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left) p) x = x := by
      intro p
      rw [Subsingleton.elim p rfl]
      rfl
    rw [hp]
    · dsimp only [HcycW]
      rfl
    · rfl
  have mk_cast_W : ∀ {n m : ℕ} (h : n = m)
      (a : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
      (z : AlgebraicTopology.Singular.Homology ℚ TW n),
      mixedKroneckerPairing ℂ TW m
          (Eq.mp (congrArg (fun t => ↥(TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) t)) h) a)
          (Eq.mp (congrArg (fun t => ↥(AlgebraicTopology.Singular.Homology ℚ TW t)) h) z) =
        mixedKroneckerPairing ℂ TW n a z := by
    intro n m h a z
    cases h
    rfl
  -- simplify the S4 right-hand side.
  have hS3_input_eq' : HodgeAtoms.Chow.ChowGroup.map ℂ u.left yC' = hS3_input := by
    change y1 = hS3_input
    exact hS3_input_eq.symm
  have hS3' := hS3
  rw [hS3_input_eq'] at hS3'
  have hbundle : HodgeAtoms.ChernOperators.chernCapPow ℂ
        ((AlgebraicGeometry.Scheme.Modules.pullback u.left).obj
          ((AlgebraicGeometry.Scheme.Modules.pullback b.left).obj L.obj)) d 1 yC' =
      HodgeAtoms.ChernOperators.chernCapPow ℂ
        ((AlgebraicGeometry.Scheme.Modules.pullback π.left).obj L.obj) d 1 yC' := by
    haveI : SheafOfModules.isInvertible C.left
        ((AlgebraicGeometry.Scheme.Modules.pullback u.left).obj
          ((AlgebraicGeometry.Scheme.Modules.pullback b.left).obj L.obj)) := inferInstance
    haveI : SheafOfModules.isInvertible C.left
        ((AlgebraicGeometry.Scheme.Modules.pullback π.left).obj L.obj) := inferInstance
    have heq := HodgeAtoms.Stack.chernCapPow_iso (F := ℂ) (X := C.left)
      ((AlgebraicGeometry.Scheme.Modules.pullback u.left).obj
        ((AlgebraicGeometry.Scheme.Modules.pullback b.left).obj L.obj))
      ((AlgebraicGeometry.Scheme.Modules.pullback π.left).obj L.obj)
      eL d 1
    exact congrArg (fun f => f yC') heq
  have hS2 := HodgeAtoms.Stack.flatPullback_chernCapPow (k := ℂ) (f := π.left) (r := 1)
    (M := L.obj) (d := d) (n := 0) (a := γ0)
  let hcast2 : (((0 : ℤ) + (d : ℤ)) + 1) = ((0 : ℤ) + 1 + (d : ℤ)) := by omega
  let hfin : (d : ℤ) + 1 = ((0 : ℤ) + (d : ℤ)) + 1 := by omega
  have hstep : HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 γ0 =
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) hfin) yC :=
    (cast_flat (f := π.left) (r := 1) (h := h0d) (x := γ) (hr := by omega)).symm
  have mp_transC : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) h2)
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) h1) x) =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) (h1.trans h2)) x := by
    intro a b c h1 h2 x
    cases h1
    cases h2
    rfl
  have mp_irrelC : ∀ {a b : ℤ} (h1 h2 : a = b)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) h1) x =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) h2) x := by
    intro a b h1 h2 x
    rw [Subsingleton.elim h1 h2]
  have hpany : ∀ (p : (((0 : ℤ) + (d : ℤ)) + 1) = ((0 : ℤ) + 1 + (d : ℤ))),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) p)
        (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 γ0) = yC' := by
    intro p
    have h1 : Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) p)
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 γ0) =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left)
          (hfin.trans p)) yC := by
      rw [hstep]
      exact mp_transC hfin p yC
    refine h1.trans ?_
    exact mp_irrelC (hfin.trans p) hdegGC1 yC
  have hS2' : HodgeAtoms.ChernOperators.chernCapPow ℂ
        ((AlgebraicGeometry.Scheme.Modules.pullback π.left).obj L.obj) d 1 yC' =
      HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 z := by
    have h := hS2
    convert h using 2
    all_goals try rfl
    exact (hpany hcast2).symm
  have hcycle_eq : HodgeAtoms.Chow.ChowGroup.map ℂ a.left
        (HodgeAtoms.ChernOperators.chernCapPow ℂ
          ((AlgebraicGeometry.Scheme.Modules.pullback b.left).obj L.obj) d 1 hS3_input) =
      HodgeAtoms.Chow.ChowGroup.map ℂ φ.left
        (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 z) := by
    rw [hS3', hbundle, hS2']
    have hφleft : φ.left = u.left ≫ a.left := by
      rw [hφua]; rfl
    simp only [hφleft, HodgeAtoms.Chow.ChowGroup.map_comp]
    rfl
  have hRHS_S4 : mixedKroneckerPairing ℂ TW 2 D₁
        (projectiveCycleClass W 1
          ((1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ a.left
            (HodgeAtoms.ChernOperators.chernCapPow ℂ
              ((AlgebraicGeometry.Scheme.Modules.pullback b.left).obj L.obj) d 1
              hS3_input))) =
      mixedKroneckerPairing ℂ TW 2 D₁
        (projectiveCycleClass W 1
          ((1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ φ.left
            (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 z))) := by
    rw [hcycle_eq]
  -- Identify the S4 equality with `lam(z)`.
  have hS4_rhs : mixedKroneckerPairing ℂ TW 2 D₁
        (projectiveCycleClass W 1
          ((1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ φ.left
            (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 z))) =
      mixedKroneckerPairing ℂ TW 2 D₁
        (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
            (LinearMap.lTensor ℚ
              (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap
              ((1 : ℚ) ⊗ₜ[ℤ] z)))) := by
    congr 2
  -- Scalar identity: the unit class pairs with `z` by the same coefficient as `Ncoef`.
  let βQ : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0 :=
    TT.singularCohomologyZeroOne (k := ℚ)
  let hKdeg : (d : ℤ) = (((0 + d : ℕ)) : ℤ) := by push_cast; omega
  let γK : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left (((0 + d : ℕ)) : ℤ) :=
    Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) hKdeg) γ
  have hkr := HodgeAtoms.ChernPairing.kronecker_cup_chernCapPow T d hSepT L d 0 βQ γK
  have mp_irrelT : ∀ {a b : ℤ} (h1 h2 : a = b)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) h1) x =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) h2) x := by
    intro a b h1 h2 x
    rw [Subsingleton.elim h1 h2]
  have mp_transT : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) h2)
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) h1) x) =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) (h1.trans h2)) x := by
    intro a b c h1 h2 x
    cases h1
    cases h2
    rfl
  have hInner : (((0 + d : ℕ)) : ℤ) = (0 : ℤ) + (d : ℤ) := by omega
  have hInnerEq : Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) hInner) γK = γ0 := by
    have hc : Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) hInner)
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) hKdeg) γ) =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left)
          (hKdeg.trans hInner)) γ := mp_transT hKdeg hInner γ
    refine hc.trans ?_
    exact mp_irrelT (hKdeg.trans hInner) h0d γ
  -- rational cup in the degree `2 * (0 + d)`.
  let n0 : ℕ := 2 * (0 + d)
  let m0 : ℕ := 2 * d
  let cupQ : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n0 :=
    TT.singularCup ℚ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
      (2 * d) 0 n0 (by omega) ((HodgeAtoms.singularCohomologyCupPower TT P).1 d) βQ
  let zK : AlgebraicTopology.Singular.Homology ℚ TT n0 :=
    projectiveCycleClass T (((0 + d : ℕ)) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γK)
  let z0 : AlgebraicTopology.Singular.Homology ℚ TT 0 :=
    projectiveCycleClass T 0 ((1 : ℚ) ⊗ₜ[ℤ] z)
  let μz : ℂ := mixedKroneckerPairing ℂ TT 0 (TT.singularCohomologyZeroOne (k := ℂ)) z0
  have hkr_z : (TT.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n0 cupQ).hom zK =
      (TT.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0 βQ).hom z0 := by
    -- hkr with the chern cap on `γK` rewritten to `z`
    convert hkr using 2
    · dsimp only [z0, z]
      rw [hInnerEq]
      rfl
  -- complexify the left side and identify it with `hPow`.
  have hratComplex_cast : ∀ {a b : ℕ} (h : a = b)
      (x : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) a),
      rationalToComplexCohomology TT b
          (Eq.mp (congrArg (fun t => ↥(TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) t)) h) x) =
        Eq.mp (congrArg (fun t => ↥(TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) t)) h)
          (rationalToComplexCohomology TT a x) := by
    intro a b h x
    cases h
    rfl
  have hcast_cupQ : ∀ {p q k : ℕ} (h : p + q = k)
      (x : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (y : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      Eq.mp (congrArg (fun t => ↥(TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) t)) h)
        (TT.singularCup ℚ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
          p q (p + q) rfl x y) =
        TT.singularCup ℚ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
          p q k h x y := by
    intro p q k h x y
    cases h
    rfl
  have mp_irrelNat : ∀ {a b : ℕ} (h1 h2 : a = b)
      (x : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) a),
      Eq.mp (congrArg (fun t => ↥(TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) t)) h1) x =
        Eq.mp (congrArg (fun t => ↥(TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) t)) h2) x := by
    intro a b h1 h2 x
    rw [Subsingleton.elim h1 h2]
  have hcup_std : TT.singularCup ℚ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
      (2 * d) 0 (2 * d) rfl ((HodgeAtoms.singularCohomologyCupPower TT P).1 d) βQ =
      (HodgeAtoms.singularCohomologyCupPower TT P).1 d := by
    have hβ : βQ = (ConcreteCategory.hom (HomologicalComplex.homologyπ
        (TopCat.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) TT) 0))
        (TT.constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ))) :=
      TopCat.singularCohomologyZeroOne_def (X := TT) (k := ℚ)
    rw [hβ]
    exact singularCup_unit_right' (X := TT) (K := ℚ) (p := 2 * d) (h := rfl) _
  have hpairN : m0 = n0 := by omega
  have hcupQ_cast : cupQ = Eq.mp (congrArg (fun t => ↥(TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) t)) hpairN)
      ((HodgeAtoms.singularCohomologyCupPower TT P).1 d) := by
    have hc := hcast_cupQ (p := 2 * d) (q := 0) (k := n0) (by omega)
      ((HodgeAtoms.singularCohomologyCupPower TT P).1 d) βQ
    rw [show TT.singularCup ℚ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
        (2 * d) 0 (2 * d + 0) rfl ((HodgeAtoms.singularCohomologyCupPower TT P).1 d) βQ =
        (HodgeAtoms.singularCohomologyCupPower TT P).1 d from hcup_std] at hc
    exact hc.symm
  have hpow_eq : hPow = rationalToComplexCohomology TT m0
      ((HodgeAtoms.singularCohomologyCupPower TT P).1 d) := by
    dsimp only [hPow, hC]
    have hcp := HodgeAtoms.coefficient_cup_power TT P d
    simp only [HodgeAtoms.rationalToComplexCohomology_apply] at hcp ⊢
    exact hcp.symm
  let aC : TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n0 :=
    rationalToComplexCohomology TT n0 cupQ
  have haC : aC = Eq.mp (congrArg (fun t => ↥(TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) t)) hpairN) hPow := by
    dsimp only [aC]
    rw [hcupQ_cast]
    rw [hratComplex_cast hpairN ((HodgeAtoms.singularCohomologyCupPower TT P).1 d)]
    rw [← hpow_eq]
  have hNat0 : (0 + d) = d := Nat.zero_add d
  have hIntNat : (((0 + d : ℕ)) : ℤ) = ((d : ℕ) : ℤ) := by exact_mod_cast hNat0
  have hγcast : Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left) hIntNat) γK = γ := by
    have hc := mp_transT hKdeg hIntNat γ
    refine hc.trans ?_
    have hi := mp_irrelT (hKdeg.trans hIntNat) (rfl : (d : ℤ) = (d : ℤ)) γ
    exact hi.trans (by rfl)
  have hpairN_eq : hpairN = congrArg (fun t : ℕ => 2 * t) hNat0.symm := by
    apply Subsingleton.elim
  have hcl_cast : Eq.mp (congrArg (fun t => ↥(AlgebraicTopology.Singular.Homology ℚ TT t)) hpairN)
      (projectiveCycleClass T (d : ℤ) tFund) = zK := by
    have hpc := pc_cast_T hNat0 γK
    rw [hγcast] at hpc
    -- both casts are the same cast of the projective cycle class
    have hclt : (projectiveCycleClass T ((d : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ)) =
        projectiveCycleClass T (d : ℤ) tFund := rfl
    rw [← hclt] at hpc ⊢
    have cast_inv : ∀ {A B : Type} (h : A = B) (x : A) (y : B),
        Eq.mp h x = y → Eq.mp h.symm y = x := by
      intro A B h x y hxy
      cases h
      exact hxy.symm
    have hpc_std : Eq.mp (congrArg (fun t : ℕ => ↥(AlgebraicTopology.Singular.Homology ℚ TT (2 * t))) hNat0)
        zK = projectiveCycleClass T ((d : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ) := hpc
    rw [hpairN_eq]
    exact cast_inv (congrArg (fun t : ℕ => ↥(AlgebraicTopology.Singular.Homology ℚ TT (2 * t))) hNat0) zK
      (projectiveCycleClass T ((d : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ) :
        AlgebraicTopology.Singular.Homology ℚ TT (2 * d)) hpc_std
  have hN_eq : Ncoef = mixedKroneckerPairing ℂ TT n0 aC zK := by
    have hmk := mk_cast_T hpairN (a := hPow) (z := projectiveCycleClass T (d : ℤ) tFund)
    -- LHS of hmk is `mixed` with cast hPow and cast tFund
    have h1 : mixedKroneckerPairing ℂ TT n0 aC zK =
        mixedKroneckerPairing ℂ TT n0
          (Eq.mp (congrArg (fun t => ↥(TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) t)) hpairN) hPow)
          (Eq.mp (congrArg (fun t => ↥(AlgebraicTopology.Singular.Homology ℚ TT t)) hpairN)
            (projectiveCycleClass T (d : ℤ) tFund)) := by
      rw [haC, hcl_cast]
    rw [h1]
    dsimp only [Ncoef]
    exact hmk.symm
  have hcomplexL : mixedKroneckerPairing ℂ TT n0 aC zK =
      algebraMap ℚ ℂ ((TT.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n0 cupQ).hom zK) := by
    dsimp only [aC]
    exact HodgeAtoms.ChernPairing.changeQC_mixedKronecker TT n0 cupQ zK
  have hcomplexR : μz = algebraMap ℚ ℂ
      ((TT.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0 βQ).hom z0) := by
    dsimp only [μz, z0]
    rw [← rationalToComplexCohomology_zero_one' TT]
    exact HodgeAtoms.ChernPairing.changeQC_mixedKronecker TT 0 βQ
      (projectiveCycleClass T 0 ((1 : ℚ) ⊗ₜ[ℤ] z))
  have hμ_eq_N : μz = Ncoef := by
    rw [hcomplexR, ← hkr_z, ← hcomplexL]
    exact hN_eq.symm
  -- Identify the S4 identity with the target pairing.
  let cupS4 : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (1 + d)) :=
    TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
      2 (2 * d) (2 * (1 + d)) (by omega) D₁ α₁
  let S4cyc : AlgebraicTopology.Singular.Homology ℚ TW (2 * (1 + d)) :=
    projectiveCycleClass W (((1 + d : ℕ)) : ℤ)
      ((1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ a.left yS4)
  let cupT : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (d + 1)) :=
    TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
      2 (2 * d) (2 * (d + 1)) hdeg D₁ α₁
  let targetCyc : AlgebraicTopology.Singular.Homology ℚ TW (2 * (d + 1)) :=
    projectiveCycleClass W (((d + 1 : ℕ)) : ℤ)
      (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
        (LinearMap.lTensor ℚ
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tFund))
  let lamZ : ℂ := mixedKroneckerPairing ℂ TW 2 D₁
    (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
      (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
        (LinearMap.lTensor ℚ
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap
          ((1 : ℚ) ⊗ₜ[ℤ] z))))
  let lamT : ℂ := mixedKroneckerPairing ℂ TW 2 D₁
    (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
      (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
        (LinearMap.lTensor ℚ
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt)))
  -- The right-hand side of S4 is `lamZ`.
  have hS4_RHS_lam : mixedKroneckerPairing ℂ TW 2 D₁
        (projectiveCycleClass W 1
          ((1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ a.left
            (HodgeAtoms.ChernOperators.chernCapPow ℂ
              ((AlgebraicGeometry.Scheme.Modules.pullback b.left).obj L.obj) d 1
              (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hRev) yS4)))) =
      lamZ := by
    dsimp only [lamZ]
    have hS3_unfold : hS3_input =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hRev) yS4 := rfl
    rw [← hS3_unfold]
    rw [hRHS_S4, hS4_rhs]
  -- Left-hand side of S4 as `Ncoef` times the base pairing.
  have hpair_smul : ∀
      (x : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (1 + d)))
      (q : AlgebraicTopology.Singular.Homology ℚ TW (2 * (1 + d))),
      mixedKroneckerPairing ℂ TW (2 * (1 + d)) (Ncoef • x) q =
        Ncoef * mixedKroneckerPairing ℂ TW (2 * (1 + d)) x q := by
    intro x q
    have h := congrArg (fun f => f q)
      (LinearMap.map_smul (mixedKroneckerPairing ℂ TW (2 * (1 + d))) Ncoef x)
    simpa [smul_eq_mul] using h
  have hcup_smul : TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
        2 (2 * d) (2 * (1 + d)) (by omega) D₁ A =
      Ncoef • cupS4 := by
    dsimp only [A, cupS4]
    rw [show Ncoef • α₁ = Ncoef • α₁ from rfl]
    exact (by
      have h := LinearMap.map_smul
        (show _ →ₗ[ℂ] _ from
          { toFun := fun x => TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv
              (MonoidalCategory.leftUnitor _).hom 2 (2 * d) (2 * (1 + d)) (by omega) D₁ x
            map_add' := by intro x y; simp only [LinearMap.map_add]
            map_smul' := by intro c x; simp only [LinearMap.map_smul, RingHom.id_apply] })
        Ncoef α₁
      exact h)
  have hS4_base : Ncoef * mixedKroneckerPairing ℂ TW (2 * (1 + d)) cupS4 S4cyc = lamZ := by
    have h := hS4
    dsimp only at h
    rw [hS4_RHS_lam] at h
    have hl : mixedKroneckerPairing ℂ TW (2 * (1 + d))
        (TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
          2 (2 * d) (2 * (1 + d)) (by omega) D₁ A) S4cyc =
        Ncoef * mixedKroneckerPairing ℂ TW (2 * (1 + d)) cupS4 S4cyc := by
      rw [hcup_smul, hpair_smul]
    rw [hl] at h
    exact h
  -- transport `S4base` across the degree change `2 * (1 + d) = 2 * (d + 1)`.
  have mp_irrelW : ∀ {a b : ℤ} (h1 h2 : a = b)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left) h1) x =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left) h2) x := by
    intro a b h1 h2 x
    rw [Subsingleton.elim h1 h2]
  have mp_transW : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left) h2)
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left) h1) x) =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left) (h1.trans h2)) x := by
    intro a b c h1 h2 x
    cases h1
    cases h2
    rfl
  have mp_irrelG : ∀ {a b : ℤ} (h1 h2 : a = b)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h1) x =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h2) x := by
    intro a b h1 h2 x
    rw [Subsingleton.elim h1 h2]
  have mp_transG : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h2)
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h1) x) =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) (h1.trans h2)) x := by
    intro a b c h1 h2 x
    cases h1
    cases h2
    rfl
  have cast_mapG : ∀ {ka kb : ℤ} (h : ka = kb)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left ka),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h)
          (HodgeAtoms.Chow.ChowGroup.map ℂ u.left x) =
        HodgeAtoms.Chow.ChowGroup.map ℂ u.left
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) h) x) := by
    intro ka kb h x
    cases h
    rfl
  have cast_selfC : ∀ {a : ℤ} (h : a = a)
      (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left a),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left) h) x = x := by
    intro a h x
    rw [Subsingleton.elim h rfl]
    rfl
  have hNatD : (1 + d) = (d + 1) := by omega
  have hBig : (((1 + d : ℕ)) : ℤ) = (((d + 1 : ℕ)) : ℤ) := by exact_mod_cast hNatD
  have hcast_cycle : Eq.mp (congrArg (fun t : ℕ => ↥(AlgebraicTopology.Singular.Homology ℚ TW t))
        (by omega : 2 * (1 + d) = 2 * (d + 1))) S4cyc = targetCyc := by
    -- apply `pc_cast_W` and rewrite the underlying Chow class
    have hpc := pc_cast_W hNatD (HodgeAtoms.Chow.ChowGroup.map ℂ a.left yS4)
    -- hpc casts S4cyc to projectiveCycleClass W (d+1) (1 ⊗ cast input)
    have hpc' : Eq.mp (congrArg (fun t : ℕ => ↥(AlgebraicTopology.Singular.Homology ℚ TW (2 * t))) hNatD)
          (projectiveCycleClass W (((1 + d : ℕ)) : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ a.left yS4)) =
        projectiveCycleClass W (((d + 1 : ℕ)) : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left)
            hBig) (HodgeAtoms.Chow.ChowGroup.map ℂ a.left yS4)) := hpc
    have hbigHom : (by omega : 2 * (1 + d) = 2 * (d + 1)) =
        congrArg (fun t : ℕ => 2 * t) hNatD := by apply Subsingleton.elim
    rw [hbigHom]
    -- hpc' is the same cast
    have hpc'' : Eq.mp (congrArg (fun t : ℕ => ↥(AlgebraicTopology.Singular.Homology ℚ TW t))
          (congrArg (fun t : ℕ => 2 * t) hNatD)) S4cyc =
        projectiveCycleClass W (((d + 1 : ℕ)) : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left)
            hBig) (HodgeAtoms.Chow.ChowGroup.map ℂ a.left yS4)) := by
      simpa only [S4cyc] using hpc'
    rw [hpc'']
    dsimp only [targetCyc]
    congr 1
    -- show the Chow input equals `map φ (flat π γ)`
    have hInput : Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left) hBig)
          (HodgeAtoms.Chow.ChowGroup.map ℂ a.left yS4) =
        HodgeAtoms.Chow.ChowGroup.map ℂ φ.left
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 γ) := by
      have h1 := cast_mapW hBig yS4
      refine h1.trans ?_
      have hcast_yS4 : Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hBig) yS4 =
          Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left)
            (hNat1.trans hBig)) y1 := by
        dsimp only [yS4]
        exact mp_transG hNat1 hBig y1
      rw [hcast_yS4]
      change HodgeAtoms.Chow.ChowGroup.map ℂ a.left
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left)
            (hNat1.trans hBig)) (HodgeAtoms.Chow.ChowGroup.map ℂ u.left yC')) =
        HodgeAtoms.Chow.ChowGroup.map ℂ φ.left
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 γ)
      rw [cast_mapG (hNat1.trans hBig) yC']
      have hcast_yC' : Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left)
            (hNat1.trans hBig)) yC' = yC := by
        dsimp only [yC']
        have hc := mp_transC hdegGC1 (hNat1.trans hBig) yC
        refine hc.trans ?_
        have hp : (hdegGC1.trans (hNat1.trans hBig)) = (by omega : ((d : ℤ) + 1) = ((d : ℤ) + 1)) := by
          apply Subsingleton.elim
        rw [hp]
        exact cast_selfC rfl yC
      rw [hcast_yC']
      have hφleft : φ.left = u.left ≫ a.left := by
        rw [hφua]; rfl
      simp only [hφleft, HodgeAtoms.Chow.ChowGroup.map_comp]
      rfl
    rw [hInput, hpow_expr,
      HodgeAtoms.Stack.lTensor_toIntLinearMap_tmul,
      HodgeAtoms.Stack.lTensor_toIntLinearMap_tmul]
  -- Cancel `Ncoef` and apply the fibre constancy linearity identity.
  -- Transport the base pairing to the degrees of the target.
  have hEq : 2 * (1 + d) = 2 * (d + 1) := by omega
  have hcast_cup_gen : ∀ {p q k l : ℕ} (h1 : p + q = k) (h2 : k = l)
      (x : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p)
      (y : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
      Eq.mp (congrArg (fun t => ↥(TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) t)) h2)
        (TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
          p q k h1 x y) =
      TW.singularCup ℂ (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
        p q l (h1.trans h2) x y := by
    intro p q k l h1 h2 x y
    cases h2
    rfl
  have hcast_cup : Eq.mp (congrArg (fun t => ↥(TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) t)) hEq) cupS4 = cupT := by
    have h := hcast_cup_gen (p := 2) (q := 2 * d) (k := 2 * (1 + d)) (l := 2 * (d + 1))
      (by omega) hEq D₁ α₁
    exact h
  have hbase_eq_target : mixedKroneckerPairing ℂ TW (2 * (d + 1)) cupT targetCyc =
      mixedKroneckerPairing ℂ TW (2 * (1 + d)) cupS4 S4cyc := by
    have hmk := mk_cast_W hEq (a := cupS4) (z := S4cyc)
    rw [hcast_cycle, hcast_cup] at hmk
    exact hmk
  -- Apply the fibre constancy linearity identity.
  have hS6 := HodgeAtoms.Stack.nodalCurve_lam_eq_mul_zero_one
    (d := d) (Y := Y) (W := W) n T eta φ t₀ ht₀ D₁ z
  have hz0 : z0 = projectiveCycleClass T ((0 : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] z) := rfl
  have hmu_raw : mixedKroneckerPairing ℂ TT 0 (TT.singularCohomologyZeroOne (k := ℂ))
      (projectiveCycleClass T ((0 : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] z)) = Ncoef := by
    rw [← hz0]
    exact hμ_eq_N
  have hS6' : lamZ = lamT * Ncoef := by
    dsimp only at hS6
    rw [hmu_raw] at hS6
    simpa only [lamZ, lamT, tPt, π, TT, TW] using hS6
  -- Final cancellation.
  have hprod : Ncoef * mixedKroneckerPairing ℂ TW (2 * (d + 1)) cupT targetCyc =
      Ncoef * lamT := by
    calc
      Ncoef * mixedKroneckerPairing ℂ TW (2 * (d + 1)) cupT targetCyc =
          Ncoef * mixedKroneckerPairing ℂ TW (2 * (1 + d)) cupS4 S4cyc := by
            rw [hbase_eq_target]
      _ = lamZ := hS4_base
      _ = lamT * Ncoef := hS6'
      _ = Ncoef * lamT := by ring
  have hfinal : mixedKroneckerPairing ℂ TW (2 * (d + 1)) cupT targetCyc = lamT :=
    mul_left_cancel₀ hNne hprod
  rw [hcup]
  have hD1_apply : (ordinaryCohomologyPullback ℂ p₁Top.hom
        (DirectSum.lof ℂ ℕ
          (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D)) 2 =
      D₁ := by
    rw [HodgeAtoms.Stack.ordinaryCohomologyPullback_apply (K := ℂ) (X := TW) (Z := TY)
      (f := p₁Top) (r := 2)]
    rfl
  rw [hD1_apply]
  change mixedKroneckerPairing ℂ TW (2 * (d + 1)) cupT targetCyc = lamT
  exact hfinal


end HodgeAtoms.Stack
