module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.exists_summand_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.eval_linear_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_chart_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_of_pullback_id
import Oka.AlgebraicGeometry.Modules.QuasicoherentSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.translation_section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.torus_section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RamificationAlgebraicClosure
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.QuasiCompact
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.proj_quotient_points
import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import Hironaka.Algebra.SymmetricAlgebra.Away
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.DualClosedPoints
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerSheafification
import StacksFrontier.AlgebraicGeometry.Variety.Projective.ProjectiveSpectrumSurjection
import StacksFrontier.LinearAlgebra.SymmetricPower.BaseChange
import TauCeti.RingTheory.TensorProduct.Quotient

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)
lemma eigenweight_eq_of_apply_ne_zero
    {K' : Type*} [Field K'] [Infinite K']
    {M : Type*} [AddCommGroup M] [Module K' M]
    (ℓ : M →ₗ[K'] K') (T : K'ˣ → M →ₗ[K'] M)
    (hT : ∀ (t : K'ˣ) (w : M), ℓ w = 0 → ℓ (T t w) = 0)
    {b c : ℤ} {u v : M}
    (hu : ∀ t : K'ˣ, T t u = ((t : K') ^ b) • u)
    (hv : ∀ t : K'ˣ, T t v = ((t : K') ^ c) • v)
    (hℓu : ℓ u ≠ 0) (hℓv : ℓ v ≠ 0) :
    b = c := by
  by_contra hne
  have hμ : (fun _ : Fin 1 => b) ≠ (fun _ : Fin 1 => c) := by
    intro h
    exact hne (by simpa using congrFun h 0)
  have hchar := (TauCeti.weightChar_injective (K := K') (κ := Fin 1)).ne hμ
  obtain ⟨s, hs⟩ := DFunLike.ne_iff.mp hchar
  have hunit : (s 0) ^ b ≠ (s 0) ^ c := by
    intro hEq
    apply hs
    simp only [TauCeti.weightChar_apply, TauCeti.torusCharacter_def]
    rw [Fin.prod_univ_one, Fin.prod_univ_one, hEq]
  have ht : ((s 0 : K'ˣ) : K') ^ b ≠ ((s 0 : K'ˣ) : K') ^ c := by
    intro hEq
    apply hunit
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
    exact hEq
  have hw : ℓ (ℓ v • u - ℓ u • v) = 0 := by
    simp [map_sub, map_smul, smul_eq_mul, mul_comm]
  have hpres := hT (s 0) (ℓ v • u - ℓ u • v) hw
  have hcalc : ℓ (T (s 0) (ℓ v • u - ℓ u • v)) =
      (ℓ u * ℓ v) * (((s 0 : K'ˣ) : K') ^ b - ((s 0 : K'ˣ) : K') ^ c) := by
    simp [hu (s 0), hv (s 0), map_sub, map_smul, smul_eq_mul]
    ring
  rw [hcalc] at hpres
  have hdiff := (mul_eq_zero.mp hpres).resolve_left (mul_ne_zero hℓu hℓv)
  exact ht (sub_eq_zero.mp hdiff)

/-- Evaluation of the rank-one character monomial at a unit point of the split torus. -/
theorem chartEigen_monomial_eval {R : Type} [CommRing R] (t : Rˣ) (b : ℤ) :
    (ClosedPointAction.firstStage (R := R)
          (ClosedPointAction.pointsEquiv (R := R) |>.symm t)).ofConv
        (MonoidAlgebra.single (χ b) (1 : R)) =
      ((t ^ b : Rˣ) : R) := by
  simp only [ClosedPointAction.pointsEquiv, MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  rw [TauCeti.SplitTorus.pointsMulEquiv_symm_apply, WithConv.ofConv_toConv,
    TauCeti.DiagonalizableGroup.point_single_one, TauCeti.freeAbelianCharEquiv_symm_apply_ofAdd,
    Finsupp.prod_fintype _ _ (fun _ => zpow_zero _), Fin.prod_univ_one,
    MulEquiv.funUnique_symm_apply, Finsupp.single_eq_same]

/-- Module.compHom along the base-ring map agrees with the statement `Module R` on sections,
given that the statement `algebraMap` equals that base-ring map (true when the statement
`Algebra` is `toAlgebra` of the map, as at the unique call site). -/
theorem chartEigen_compHom_smul_eq_sections_smul
    {R : Type} [CommRing R] {X : Scheme} [X.Over (Spec (CommRingCat.of R))]
    (E : X.Modules) (U : X.Opens)
    [Module Γ(X, U) Γ(E, U)]
    [modR : Module R Γ(E, U)] [Algebra R Γ(X, U)] [IsScalarTower R Γ(X, U) Γ(E, U)]
    (halg : ((X.baseRingToStructurePresheaf R).app (op U)).hom = algebraMap R Γ(X, U))
    (r : R) (x : Γ(E, U)) :
    let f := ((X.baseRingToStructurePresheaf R).app (op U)).hom
    @HSMul.hSMul R Γ(E, U) Γ(E, U)
        (@instHSMul R Γ(E, U) (Module.compHom Γ(E, U) f).toSMul) r x =
      @HSMul.hSMul R Γ(E, U) Γ(E, U) (@instHSMul R Γ(E, U) modR.toSMul) r x := by
  intro f
  change f r • x = r • x
  rw [← IsScalarTower.algebraMap_smul (Γ(X, U)) r x, ← halg]

/-- Points action of a unit on a pure weight-b chart section scales by `t ^ b`. -/
theorem chartEigen_pointsAction_smul_of_mem_weightSpace {R : Type} [CommRing R]
    {V : Type} [AddCommGroup V] [Module R V]
    [TauCeti.Comodule R (H[R]) V] (t : Rˣ) {b : ℤ} {v : V}
    (hv : v ∈ TauCeti.DiagonalizableGroup.weightSpace V (CoalgHom.id R (H[R])) (χ b)) :
    let g : WithConv (H[R] →ₐ[R] R) :=
      ClosedPointAction.firstStage (R := R) (ClosedPointAction.pointsEquiv (R := R) |>.symm t)
    let φ := TauCeti.Comodule.pointsAction V g
    let lid := TensorProduct.lid R V
    (lid.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ lid.symm.toLinearMap) v = ((t ^ b : Rˣ) : R) • v := by
  intro g φ lid
  have hφ : (φ : R ⊗[R] V →ₗ[R] R ⊗[R] V) =
      TauCeti.Comodule.endOfPoint V g.ofConv :=
    TauCeti.Comodule.pointsAction_toLinearMap V g
  have heval :
      g.ofConv (MonoidAlgebra.single (χ b) (1 : R)) = ((t ^ b : Rˣ) : R) := by
    dsimp [g]
    exact chartEigen_monomial_eval (R := R) t b
  have hend :
      TauCeti.Comodule.endOfPoint V
          (g.ofConv.comp (BialgHom.id R (H[R]) : H[R] →ₐ[R] H[R]))
          ((1 : R) ⊗ₜ[R] v) =
        ((1 : R) * g.ofConv (MonoidAlgebra.single (χ b) (1 : R))) ⊗ₜ[R] v :=
    TauCeti.DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace (V := V)
      (BialgHom.id R (H[R])) g.ofConv (1 : R) hv
  have hid : g.ofConv.comp (BialgHom.id R (H[R]) : H[R] →ₐ[R] H[R]) = g.ofConv := by
    ext z
    simp [BialgHom.id_toAlgHom]
  refine (Eq.trans ?_ (TensorProduct.lid_tmul v ((t ^ b : Rˣ) : R))).trans ?_
  · change lid (φ (lid.symm v)) = lid (((t ^ b : Rˣ) : R) ⊗ₜ[R] v)
    rw [TensorProduct.lid_symm_apply v]
    change lid ((φ : R ⊗[R] V →ₗ[R] R ⊗[R] V) ((1 : R) ⊗ₜ[R] v)) = _
    rw [hφ, ← hid, hend, one_mul, heval]
  · rfl


end HodgeAtoms
