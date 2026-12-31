module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import Mathlib.RingTheory.Henselian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators_public.chernOperator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Algebra.Homology.GrothendieckAbelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.rational_cap_two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.compatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.all_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_operator_one
public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology MonoidalCategory TauCeti
open TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct
namespace HodgeAtoms

/-- Moving a map into the Chow groups along an equality of degrees, after tensoring with `ℚ`. -/
private theorem cast_map_tensor {Y : Scheme.{0}} [IsLocallyNoetherian Y] {A : Type}
    [AddCommGroup A] {a b : ℤ} (h : a = b) (F : A →+ ChowGroup Y a) (G : A →+ ChowGroup Y b)
    (hFG : ∀ x, Eq.mp (congrArg (ChowGroup Y) h) (F x) = G x) (α : TensorProduct ℤ ℚ A) :
    cast (congrArg (fun t => TensorProduct ℤ ℚ (ChowGroup Y t)) h)
        (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) F.toIntLinearMap α) =
      TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) G.toIntLinearMap α := by
  subst h
  obtain rfl : F = G := AddMonoidHom.ext hFG
  rfl

/-- Two `ℚ`-linear maps that agree on integral classes agree after tensoring with `ℚ`. -/
private theorem eq_of_integral {A B H H' : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup H] [Module ℚ H] [AddCommGroup H'] [Module ℚ H']
    (G : A →+ B) (P : TensorProduct ℤ ℚ B →ₗ[ℚ] H) (Q : TensorProduct ℤ ℚ A →ₗ[ℚ] H')
    (R : H' →ₗ[ℚ] H) (h : ∀ a, P ((1 : ℚ) ⊗ₜ[ℤ] G a) = R (Q ((1 : ℚ) ⊗ₜ[ℤ] a)))
    (α : TensorProduct ℤ ℚ A) :
    P (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) G.toIntLinearMap α) = R (Q α) := by
  induction α using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul q a =>
    have hB : TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) G.toIntLinearMap (q ⊗ₜ[ℤ] a) =
        q • ((1 : ℚ) ⊗ₜ[ℤ] G a) := by
      rw [TensorProduct.map_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    have hA : q ⊗ₜ[ℤ] a = q • ((1 : ℚ) ⊗ₜ[ℤ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hB, map_smul, h, hA, map_smul, map_smul]

/-- For the rational projective cycle class and the rational first Chern operator of a line
bundle, the cycle class of `c₁^CH(L) ∩ α` is the singular cap product of the rational first
Chern class with the cycle class of `α`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class"]
theorem chern_cap_cycle_class
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (m : ℕ) (α : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Y.left ((m + 1 : ℕ) : ℤ))) :
    projectiveCycleClass Y (m : ℤ)
        (cast (congrArg (fun t => TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Y.left t))
          (show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega))
          ((TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
            ((HodgeAtoms.ChernOperators.chernOperator ℂ Y.left
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFixedRankOne Y.left).obj L) 1
              ((m + 1 : ℕ) : ℤ)).toIntLinearMap)) α))
      = (TopCat.of (ComplexPoint Y)).singularCap ℚ
          (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          2 (2 * m) (2 * (m + 1)) (by omega)
          ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
              (algebraicLineBundleFirstChernClass Y d L)))
          (projectiveCycleClass Y ((m + 1 : ℕ) : ℤ) α) := by
  have hcast := cast_map_tensor (Y := Y.left)
    (show (((m + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (m : ℤ) by omega)
    (HodgeAtoms.ChernOperators.chernOperator ℂ Y.left
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFixedRankOne Y.left).obj L) 1
      ((m + 1 : ℕ) : ℤ)) (chernCapNat Y L m)
    (fun a => (incidence_correlator_count_chern_operator_one ℂ Y.left L (m : ℤ) a).trans
      (chernCapNat_apply Y L m a).symm) α
  refine (congrArg (projectiveCycleClass Y (m : ℤ)) hcast).trans ?_
  refine (eq_of_integral (chernCapNat Y L m) (projectiveCycleClass Y (m : ℤ))
    (projectiveCycleClass Y ((m + 1 : ℕ) : ℤ))
    (rationalCapTwo _ m (algebraicLineBundleFirstChernClass Y d L)) (fun a => ?_) α).trans
    (rationalCapTwo_apply _ m _ _)
  have h := (chernCapCompatible_iff Y d L m a).mp (chernCapCompatible_all Y d m L a)
  rw [integralCycleClass_apply, integralCycleClass_apply] at h
  exact h
end HodgeAtoms
