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
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_determinacy.pairing_pushforward_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.projective_fiber_product_over_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api

@[expose] public noncomputable section

attribute [local instance 100] AlgebraicGeometry.Point.analyticTopology

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack

/-- The family pairing depends only on the base class `e^* α`. -/
@[blueprint "nodal_curve_point_determinacy"]
theorem nodalCurve_pointDeterminacy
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
    (hφ₂ : φ ≫ p₂ = Over.homMk eta.of.obj.curve.toBase rfl ≫ e) :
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
    ∀ (D : TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (α₁ : TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d))
      (α₂ : TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)),
      (TopCat.singularCohomologyMap (complexAnalytification.map e) (2 * d) α₁ =
        TopCat.singularCohomologyMap (complexAnalytification.map e) (2 * d) α₂) →
      mixedKroneckerPairing ℂ TW (2 * (d + 1))
          ((ordinaryCohomologyPullback ℂ p₁Top.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D) *
            ordinaryCohomologyPullback ℂ p₂Top.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
                (2 * d) α₁)) (2 * (d + 1)))
          (projectiveCycleClass W ((d + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tFund))) =
      mixedKroneckerPairing ℂ TW (2 * (d + 1))
          ((ordinaryCohomologyPullback ℂ p₁Top.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D) *
            ordinaryCohomologyPullback ℂ p₂Top.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
                (2 * d) α₂)) (2 * (d + 1)))
          (projectiveCycleClass W ((d + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tFund))) := by
  intros
  rename_i TY TZ TW p₁Top p₂Top C π tFund D α₁ α₂ hα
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
  -- The projective intermediate scheme `G = W ×_Z T`.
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
  -- The lift `u : C ⟶ G` of `(φ, π)`.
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
  let LZ : ℕ → Type := fun r => ↥(TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let LY : ℕ → Type := fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let TG : TopCat := TopCat.of (ComplexPoint G)
  let TT : TopCat := TopCat.of (ComplexPoint T)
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
  have hαef : TopCat.singularCohomologyMap ef (2 * d) α₁ =
      TopCat.singularCohomologyMap ef (2 * d) α₂ := by
    rw [← HodgeAtoms.singularCohomologyMap_complexAnalytification e (2 * d) α₁,
      ← HodgeAtoms.singularCohomologyMap_complexAnalytification e (2 * d) α₂]
    exact hα
  let P₂₁ : HodgeAtoms.OrdinaryCohomologyRing TW ℂ :=
    ordinaryCohomologyPullback ℂ p₂f.hom (DirectSum.lof ℂ ℕ LZ (2 * d) α₁)
  let P₂₂ : HodgeAtoms.OrdinaryCohomologyRing TW ℂ :=
    ordinaryCohomologyPullback ℂ p₂f.hom (DirectSum.lof ℂ ℕ LZ (2 * d) α₂)
  have hP₂ : ordinaryCohomologyPullback ℂ af.hom P₂₁ =
      ordinaryCohomologyPullback ℂ af.hom P₂₂ := by
    apply DirectSum.ext
    intro r
    rw [ordinaryCohomologyPullback_apply, ordinaryCohomologyPullback_apply,
      ordinaryCohomologyPullback_apply, ordinaryCohomologyPullback_apply]
    by_cases hr : r = 2 * d
    · subst hr
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.lof_eq_of, DirectSum.of_eq_same]
      rw [← TopCat.singularCohomologyMap_comp_apply,
        ← TopCat.singularCohomologyMap_comp_apply, hmap_eq,
        TopCat.singularCohomologyMap_comp_apply,
        TopCat.singularCohomologyMap_comp_apply, hαef]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hr,
        DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hr]
  let P₁ : HodgeAtoms.OrdinaryCohomologyRing TW ℂ :=
    ordinaryCohomologyPullback ℂ p₁Top.hom (DirectSum.lof ℂ ℕ LY 2 D)
  let γ₁ : (TopCat.of (ComplexPoint W)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (d + 1)) := (P₁ * P₂₁) (2 * (d + 1))
  let γ₂ : (TopCat.of (ComplexPoint W)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (d + 1)) := (P₁ * P₂₂) (2 * (d + 1))
  have hγ' : TopCat.singularCohomologyMap af (2 * (d + 1)) γ₁ =
      TopCat.singularCohomologyMap af (2 * (d + 1)) γ₂ := by
    have hring : (ordinaryCohomologyPullback ℂ af.hom) (P₁ * P₂₁) =
        (ordinaryCohomologyPullback ℂ af.hom) (P₁ * P₂₂) := by
      rw [map_mul, map_mul, hP₂]
    have h := congrArg (fun q => q (2 * (d + 1))) hring
    rw [HodgeAtoms.Stack.ordinaryCohomologyPullback_apply (K := ℂ) (X := TG) (Z := TW)
        (f := af) (x := P₁ * P₂₁) (r := 2 * (d + 1)),
      HodgeAtoms.Stack.ordinaryCohomologyPullback_apply (K := ℂ) (X := TG) (Z := TW)
        (f := af) (x := P₁ * P₂₂) (r := 2 * (d + 1))] at h
    exact h
  have hγ : TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * (d + 1)) γ₁ =
      TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * (d + 1)) γ₂ := by
    rw [HodgeAtoms.singularCohomologyMap_complexAnalytification a (2 * (d + 1)) γ₁,
      HodgeAtoms.singularCohomologyMap_complexAnalytification a (2 * (d + 1)) γ₂]
    exact hγ'
  -- The Chow class is a pushforward from `G`.
  let y : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left (((d + 1 : ℕ)) : ℤ) :=
    HodgeAtoms.Chow.ChowGroup.map ℂ u.left
      (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1
        (TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))))
  have hz : LinearMap.lTensor ℚ
        (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
        (LinearMap.lTensor ℚ
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tFund) =
      (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ a.left y := by
    have hz1 : LinearMap.lTensor ℚ
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tFund =
        (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1
          (TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))) := by
      change LinearMap.lTensor ℚ
          (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))) = _
      rw [LinearMap.lTensor_tmul]
      rfl
    rw [hz1, LinearMap.lTensor_tmul]
    congr 1
    have hy : y = HodgeAtoms.Chow.ChowGroup.map ℂ u.left
        (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1
          (TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))) := rfl
    rw [hy]
    have hleft : φ.left = u.left ≫ a.left := by rw [hφua, Over.comp_left]
    simp only [hleft, HodgeAtoms.Chow.ChowGroup.map_comp]
    rfl
  change mixedKroneckerPairing ℂ TW (2 * (d + 1)) γ₁
      (projectiveCycleClass W ((d + 1 : ℕ) : ℤ)
        (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
          (LinearMap.lTensor ℚ
            (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tFund))) =
    mixedKroneckerPairing ℂ TW (2 * (d + 1)) γ₂
      (projectiveCycleClass W ((d + 1 : ℕ) : ℤ)
        (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
          (LinearMap.lTensor ℚ
            (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tFund)))
  rw [hz]
  exact HodgeAtoms.projectiveCycleClass_pairing_pushforward_congr W G a (d + 1) γ₁ γ₂ hγ y

end HodgeAtoms.Stack
