module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.base_top_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_determinacy
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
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

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack

/-- Scalar reduction: if `ε α = c • θ`, `Q` is homogeneous (`Q (r • v) = r * Q v`) and
vanishes at `0`, `Q` only depends on `ε`, and `Q` is `P` on `θ`, then `Q α = P * c`. -/
private lemma fiberScalar_eq_mul {K V H : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]
    (eps : V →ₗ[K] H) (Q : V → K) (hQ0 : Q 0 = 0)
    (hQsmul : ∀ (r : K) (v : V), Q (r • v) = r * Q v)
    {θ : H} {P c : K} {α : V} (h1 : eps α = c • θ)
    (h2 : ∀ a₁ a₂, eps a₁ = eps a₂ → Q a₁ = Q a₂)
    (h3 : ∀ a, eps a = θ → Q a = P) :
    Q α = P * c := by
  by_cases hc : c = 0
  · rw [hc, mul_zero]
    have h0 : eps α = eps 0 := by rw [h1, hc, zero_smul, map_zero]
    rw [h2 α 0 h0, hQ0]
  · have hβ : eps (c⁻¹ • α) = θ := by
      rw [map_smul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have h3β : c⁻¹ * Q α = P := (hQsmul c⁻¹ α).symm.trans (h3 _ hβ)
    have hP : Q α = c * P := by
      calc Q α = c * (c⁻¹ * Q α) := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        _ = c * P := by rw [h3β]
    rw [hP, mul_comm]

set_option linter.style.haveILetI false in
/-- Reduction of the fibre integral to one fibre: for a prestable curve family `π : C ⟶ T` over a
smooth integral projective base `T` of dimension `d` and a `ℂ`-point `t₀` of `T`, pairing
`p₁^* D ∪ p₂^* α` with the cycle class of `φ_* (π^* [T]_d)` equals the pairing of `p₁^* D` with the
cycle class of the fibre cycle `φ_* (π^* [t₀])`, times the pairing of `α` with the cycle class of
`e_* [T]_d`. -/
@[blueprint "nodal_curve_fiber_point_reduction"]
theorem nodalCurveFamily_fiberPointReduction
    (Y Z W : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    (p₁ : W ⟶ Y) (p₂ : W ⟶ Z)
    (n d : ℕ)
    (T : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [SmoothOfRelativeDimension d T.hom]
    (eta : (markedMapSlicePseudofunctor Y.hom n).obj ⟨op T⟩)
    (e : T ⟶ Z)
    (φ : Over.mk (eta.of.obj.curve.toBase ≫ T.hom) ⟶ W)
    (hφ₂ : φ ≫ p₂ = Over.homMk eta.of.obj.curve.toBase rfl ≫ e)
    (t₀ : Spec (.of ℂ) ⟶ T.left) (ht₀ : t₀ ≫ T.hom = 𝟙 _) :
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
    letI : AlgebraicGeometry.Flat π.left := inferInstance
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
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt))) *
          mixedKroneckerPairing ℂ TZ (2 * d) α
            (projectiveCycleClass Z (d : ℤ)
              (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ e.left).toIntLinearMap tFund)) := by
  intros
  rename_i TY TZ TW p₁Top p₂Top C π tFund tPt D α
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
  letI : AlgebraicGeometry.Flat π.left := inferInstance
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
  obtain ⟨θ, hunit, hspan⟩ := nodalCurve_baseTopClass d T
  have hS := nodalCurve_pointDualReduction Y Z W p₁ p₂ n d T eta e φ hφ₂ t₀ ht₀ θ hunit hspan
  have hDep := nodalCurve_pointDeterminacy Y Z W p₁ p₂ n d T eta e φ hφ₂
  have hscalar : mixedKroneckerPairing ℂ (complexAnalytification.obj T) (2 * d)
        (TopCat.singularCohomologyMap (complexAnalytification.map e) (2 * d) α)
        (projectiveCycleClass T (d : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))) =
      mixedKroneckerPairing ℂ (complexAnalytification.obj Z) (2 * d) α
        (projectiveCycleClass Z (d : ℤ)
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ e.left).toIntLinearMap
            ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
              (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))))) := by
    rw [HodgeAtoms.mixedKroneckerPairing_naturality ℂ (complexAnalytification.map e) (2 * d) α
      (projectiveCycleClass T (d : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))))]
    rw [← HodgeAtoms.projectiveCycleClass_proper_pushforward T Z e d
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))]
    rfl
  have h1 :
      TopCat.singularCohomologyMap (complexAnalytification.map e) (2 * d) α =
        (mixedKroneckerPairing ℂ TZ (2 * d) α
          (projectiveCycleClass Z (d : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ e.left).toIntLinearMap
              tFund))) • θ := by
    rw [hspan (TopCat.singularCohomologyMap (complexAnalytification.map e) (2 * d) α)]
    exact congrArg (· • θ) hscalar
  let Q : (TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)) → ℂ :=
    fun β =>
      mixedKroneckerPairing ℂ TW (2 * (d + 1))
        ((ordinaryCohomologyPullback ℂ p₁Top.hom
            (DirectSum.lof ℂ ℕ
              (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D) *
          ordinaryCohomologyPullback ℂ p₂Top.hom
            (DirectSum.lof ℂ ℕ
              (fun r => ↥(TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
              (2 * d) β)) (2 * (d + 1)))
        (projectiveCycleClass W ((d + 1 : ℕ) : ℤ)
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
            (LinearMap.lTensor ℚ
              (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tFund)))
  have hQ0 : Q 0 = 0 := by
    dsimp only [Q]
    rw [map_zero, map_zero, mul_zero, DirectSum.zero_apply, map_zero, LinearMap.zero_apply]
  have hQsmul :
      ∀ (r : ℂ) (β : TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)),
        Q (r • β) = r * Q β := by
    intro r β
    have hsmul (x : OrdinaryCohomologyRing TZ ℂ) :
        ordinaryCohomologyPullback ℂ p₂Top.hom (r • x) =
          r • ordinaryCohomologyPullback ℂ p₂Top.hom x := by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← Algebra.smul_def]
    dsimp only [Q]
    rw [LinearMap.map_smul, hsmul, mul_smul_comm, DirectSum.smul_apply,
      LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact fiberScalar_eq_mul
    (TopCat.singularCohomologyMap (complexAnalytification.map e) (2 * d)).hom Q hQ0 hQsmul h1
    (hDep D) (hS D)

end HodgeAtoms.Stack
