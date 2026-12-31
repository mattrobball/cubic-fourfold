module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
A conditional assembly of the required restricted quantum Euler multiplication map.
The coefficient trilinear form is explicit input to the existing restricted finite-dual
product; this declaration does not identify that input with actual Gromov-Witten data.
-/

public section

open scoped TensorProduct

namespace HodgeAtoms

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [Algebra K R]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The endomorphism obtained by multiplying on the left by the stated Euler class,
using the existing finite-dual product on the native scalar-extension carrier. The
basis `e` belongs to the full cohomology carrier; `φ` is the separately supplied finite
bulk family and is not identified with that basis.
-/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_quantum_kappa_multiplication"]
noncomputable def restrictedQuantumKappaMultiplication
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R)
    (c₁ unit : V) (φ : J → V) (u : R) (t : J → R) (k : J → ℤ)
    (tail : Finset J) :
    letI : Module R (V ⊗[K] R) :=
      (TensorProduct.comm K R V).symm.toAddEquiv.module R
    (V ⊗[K] R) →ₗ[R] (V ⊗[K] R) := by
  letI : Module R (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.module R
  let m := restrictedFiniteDualProduct e B hB c
  exact m
    ((c₁ ⊗ₜ[K] (1 : R)) + (unit ⊗ₜ[K] u) +
      ∑ i ∈ tail, φ i ⊗ₜ[K] (((1 : K) - (k i : K)) • t i))

/-- Pointwise formula for the conditional restricted quantum Euler multiplication map. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_quantum_kappa_multiplication_formula"]
theorem restrictedQuantumKappaMultiplication_apply
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R)
    (c₁ unit : V) (φ : J → V) (u : R) (t : J → R) (k : J → ℤ)
    (tail : Finset J) (γ : V ⊗[K] R) :
    letI : Module R (V ⊗[K] R) :=
      (TensorProduct.comm K R V).symm.toAddEquiv.module R
    restrictedQuantumKappaMultiplication e B hB c c₁ unit φ u t k tail γ =
      restrictedFiniteDualProduct e B hB c
        ((c₁ ⊗ₜ[K] (1 : R)) + (unit ⊗ₜ[K] u) +
          ∑ i ∈ tail, φ i ⊗ₜ[K] (((1 : K) - (k i : K)) • t i)) γ := by
  rfl

/-- When the tangent and bulk terms vanish, the unit term contributes `u` to its value
on the unit under the actual unit-law proposition for the supplied restricted product.
In particular this multiplication map sends 1 to `u`, unlike a derivation.
-/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_quantum_kappa_unit_value"]
theorem restrictedQuantumKappaMultiplication_unitValue :
    letI : Module R (V ⊗[K] R) :=
      (TensorProduct.comm K R V).symm.toAddEquiv.module R
    ∀ {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R)
    (unit : V) (φ : J → V) (u : R) (t : J → R) (k : J → ℤ),
    (restrictedFiniteDualProduct e B hB c
      (unit ⊗ₜ[K] (1 : R)) (unit ⊗ₜ[K] (1 : R)) = unit ⊗ₜ[K] (1 : R)) →
    restrictedQuantumKappaMultiplication e B hB c 0 unit φ u t k ∅
      (unit ⊗ₜ[K] (1 : R)) = unit ⊗ₜ[K] u := by
  intro I J instFI instDEI instFJ instDEJ e B hB c unit φ u t k hunit
  let moduleR : Module R (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.module R
  have harg : unit ⊗ₜ[K] u =
      @SMul.smul R (V ⊗[K] R) moduleR.toDistribMulAction.toSMul u
        (unit ⊗ₜ[K] (1 : R)) := by
    apply (TensorProduct.comm K V R).toAddEquiv.injective
    change (u ⊗ₜ[K] unit) = u • ((1 : R) ⊗ₜ[K] unit)
    rw [TensorProduct.tmul_eq_smul_one_tmul]
  have hmap :=
    (restrictedFiniteDualProduct e B hB c).map_smul u (unit ⊗ₜ[K] (1 : R))
  have hmapApply := congrArg (fun f => f (unit ⊗ₜ[K] (1 : R))) hmap
  simp only [restrictedQuantumKappaMultiplication, TensorProduct.zero_tmul,
    Finset.sum_empty, add_zero, zero_add]
  calc
    ((restrictedFiniteDualProduct e B hB c) (unit ⊗ₜ[K] u))
        (unit ⊗ₜ[K] (1 : R)) =
      ((restrictedFiniteDualProduct e B hB c)
        (@SMul.smul R (V ⊗[K] R) moduleR.toDistribMulAction.toSMul u
          (unit ⊗ₜ[K] (1 : R)))) (unit ⊗ₜ[K] (1 : R)) :=
      congrArg (fun z => (restrictedFiniteDualProduct e B hB c z)
        (unit ⊗ₜ[K] (1 : R))) harg
    _ = (u • (restrictedFiniteDualProduct e B hB c
          (unit ⊗ₜ[K] (1 : R)))) (unit ⊗ₜ[K] (1 : R)) := hmapApply
    _ = @SMul.smul R (V ⊗[K] R) moduleR.toDistribMulAction.toSMul u
          (restrictedFiniteDualProduct e B hB c
            (unit ⊗ₜ[K] (1 : R)) (unit ⊗ₜ[K] (1 : R))) := rfl
    _ = @SMul.smul R (V ⊗[K] R) moduleR.toDistribMulAction.toSMul u
          (unit ⊗ₜ[K] (1 : R)) :=
      congrArg (fun z => @SMul.smul R (V ⊗[K] R)
        moduleR.toDistribMulAction.toSMul u z) hunit
    _ = unit ⊗ₜ[K] u := harg.symm

/-- Nonvacuity recipe at `Spec ℂ`: use the singleton unit basis, scalar Poincare
pairing, ordinary scalar triple product, formal coefficient ring `PowerSeries ℂ`, and
its variable. The proposition records the standard pairing's nondegeneracy and the
resulting value of the constructed multiplication map on 1.
-/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_quantum_kappa_specC_nonvacuity"]
theorem restrictedQuantumKappaMultiplication_specC_nonvacuity :
    letI : Module (PowerSeries ℂ) (ℂ ⊗[ℂ] PowerSeries ℂ) :=
      (TensorProduct.comm ℂ (PowerSeries ℂ) ℂ).symm.toAddEquiv.module (PowerSeries ℂ)
    ∃ hB : (LinearMap.BilinForm.linMulLin
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).Nondegenerate,
      ∃ c : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] PowerSeries ℂ,
        (∀ a b d, c a b d = algebraMap ℂ (PowerSeries ℂ) (a * b * d)) ∧
        restrictedQuantumKappaMultiplication
          (Module.Basis.singleton Unit ℂ)
          (LinearMap.BilinForm.linMulLin
            (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) hB c
          0 1 (fun i : Empty => Empty.elim i) PowerSeries.X
          (fun i : Empty => Empty.elim i) (fun i : Empty => Empty.elim i) ∅
          ((1 : ℂ) ⊗ₜ[ℂ] (1 : PowerSeries ℂ)) =
            (1 : ℂ) ⊗ₜ[ℂ] PowerSeries.X := by
  classical
  let B := LinearMap.BilinForm.linMulLin
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  let c : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] PowerSeries ℂ :=
    LinearMap.mk₂ ℂ
      (fun a b => (Algebra.linearMap ℂ (PowerSeries ℂ)).comp
        (LinearMap.mulLeft ℂ (a * b)))
      (by
        intro a a' b
        ext n
        by_cases hn : n = 0
        · simp [hn]
          ring
        · simp [PowerSeries.coeff_C, hn])
      (by
        intro r a b
        ext n
        by_cases hn : n = 0
        · simp [hn]
        · simp [PowerSeries.coeff_C, hn])
      (by
        intro a b b'
        ext n
        by_cases hn : n = 0
        · simp [hn]
          ring
        · simp [PowerSeries.coeff_C, hn])
      (by
        intro r a b
        ext n
        by_cases hn : n = 0
        · simp [hn]
          ring
        · simp [PowerSeries.coeff_C, hn])
  have hB : B.Nondegenerate := by
    constructor <;> intro x hx
    · have hx1 := hx 1
      simpa [B] using hx1
    · have h1x := hx 1
      simpa [B] using h1x
  have hdual : B.dualBasis hB (Module.Basis.singleton Unit ℂ) Unit.unit = 1 := by
    simpa [B] using
      (LinearMap.BilinForm.apply_dualBasis_left hB
        (Module.Basis.singleton Unit ℂ) Unit.unit Unit.unit)
  have hunit : restrictedFiniteDualProduct (Module.Basis.singleton Unit ℂ) B hB c
      ((1 : ℂ) ⊗ₜ[ℂ] (1 : PowerSeries ℂ))
      ((1 : ℂ) ⊗ₜ[ℂ] (1 : PowerSeries ℂ)) =
        (1 : ℂ) ⊗ₜ[ℂ] (1 : PowerSeries ℂ) := by
    simpa [c, hdual] using
      (restrictedFiniteDualProduct_basis
        (Module.Basis.singleton Unit ℂ) B hB c Unit.unit Unit.unit)
  refine ⟨hB, c, ?_, ?_⟩
  · intro a b d
    rfl
  · simpa [B] using
      (restrictedQuantumKappaMultiplication_unitValue
        (Module.Basis.singleton Unit ℂ) B hB c
        (1 : ℂ) (fun i : Empty => Empty.elim i) PowerSeries.X
        (fun i : Empty => Empty.elim i) (fun i : Empty => Empty.elim i) hunit)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_quantum_kappa_pairing_characterization"]
theorem restrictedQuantumKappaMultiplication_pairing_characterization
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R)
    (c₁ unit v z : V) (φ : J → V) (u : R) (t : J → R)
    (k : J → ℤ) (tail : Finset J) :
    letI : Module R (V ⊗[K] R) :=
      (TensorProduct.comm K R V).symm.toAddEquiv.module R
    (B.baseChange R)
      ((TensorProduct.comm K R V).symm
        (restrictedQuantumKappaMultiplication e B hB c c₁ unit φ u t k tail
          (v ⊗ₜ[K] (1 : R))))
      ((1 : R) ⊗ₜ[K] z) =
        c c₁ v z +
          u * c unit v z +
          ∑ i ∈ tail,
            ((((1 : K) - (k i : K)) • t i) * c (φ i) v z) := by
  let m := restrictedFiniteDualProduct e B hB c
  let moduleAction : Module R (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.module R
  have hfactor (x : V) (r : R) :
      x ⊗ₜ[K] r =
        @SMul.smul R (V ⊗[K] R) moduleAction.toSMul r
          (x ⊗ₜ[K] (1 : R)) := by
    apply (TensorProduct.comm K V R).toAddEquiv.injective
    change r ⊗ₜ[K] x = r • ((1 : R) ⊗ₜ[K] x)
    rw [TensorProduct.tmul_eq_smul_one_tmul]
  let flip : (R ⊗[K] V) ≃ₗ[R] (V ⊗[K] R) :=
    (@AddEquiv.linearEquiv R _ _ _ _ _ inferInstance
      (TensorProduct.comm K R V).symm.toAddEquiv).symm
  let q : @LinearMap R R _ _ (RingHom.id R) (V ⊗[K] R) R _ _
      moduleAction inferInstance :=
    ((B.baseChange R).flip ((1 : R) ⊗ₜ[K] z)).comp
      (flip.symm.toLinearMap.comp (m.flip (v ⊗ₜ[K] (1 : R))))
  have hterm (x : V) (r : R) :
      q (x ⊗ₜ[K] r) = r * c x v z := by
    calc
      q (x ⊗ₜ[K] r) = q
          (@SMul.smul R (V ⊗[K] R) moduleAction.toSMul r
            (x ⊗ₜ[K] (1 : R))) := by rw [hfactor]
      _ = r * q (x ⊗ₜ[K] (1 : R)) := by
        exact q.map_smul r (x ⊗ₜ[K] (1 : R))
      _ = r * c x v z := by
        change r * ((B.baseChange R)
          ((TensorProduct.comm K R V).symm
            (m (x ⊗ₜ[K] (1 : R)) (v ⊗ₜ[K] (1 : R))))
          ((1 : R) ⊗ₜ[K] z)) = r * c x v z
        rw [restrictedFiniteDualProduct_pairing_arbitrary]
  rw [restrictedQuantumKappaMultiplication_apply]
  change q ((c₁ ⊗ₜ[K] (1 : R)) + (unit ⊗ₜ[K] u) +
      ∑ i ∈ tail, φ i ⊗ₜ[K] (((1 : K) - (k i : K)) • t i)) = _
  simp only [LinearMap.map_add, map_sum, hterm]
  simp

/-- The conditional quantum kappa multiplication endomorphism does not depend on the
chosen finite basis of the full cohomology space. All geometric, coefficient, bulk,
unit, and Novikov data are held fixed while the two full bases vary independently.
-/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_quantum_kappa_multiplication_basis_independent"]
theorem restrictedQuantumKappaMultiplication_basis_independent
    {I₂ : Type*} [Fintype I₂] [DecidableEq I₂]
    (e : Module.Basis I K V) (e₂ : Module.Basis I₂ K V)
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R)
    (c₁ unit : V) (φ : J → V) (u : R) (t : J → R) (k : J → ℤ)
    (tail : Finset J) :
    letI : Module R (V ⊗[K] R) :=
      (TensorProduct.comm K R V).symm.toAddEquiv.module R
    restrictedQuantumKappaMultiplication e B hB c c₁ unit φ u t k tail =
      restrictedQuantumKappaMultiplication e₂ B hB c c₁ unit φ u t k tail := by
  let E := (c₁ ⊗ₜ[K] (1 : R)) + (unit ⊗ₜ[K] u) +
    ∑ i ∈ tail, φ i ⊗ₜ[K] (((1 : K) - (k i : K)) • t i)
  change restrictedFiniteDualProduct e B hB c E =
    restrictedFiniteDualProduct e₂ B hB c E
  have hproduct := restrictedFiniteDualProduct_basis_independent e e₂ B hB c
  exact congrArg (fun product => product E) hproduct

end HodgeAtoms
