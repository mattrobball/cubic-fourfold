module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_negate_z
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Mathlib.Algebra.DirectSum.Algebra

import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.borel_projection_formula
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dual.Lemmas

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct BigOperators

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ

/-! ### Generic parity involution on `ℕ`-graded `ℂ`-algebras -/

/-- The degree-parity involution on any `ℕ`-graded `ℂ`-algebra `⨁ n, G n`, multiplying degree `n`
by `(-1)^n`. -/
def gradedParityAlgEquiv (G : ℕ → Type*) [∀ n, AddCommGroup (G n)] [∀ n, Module ℂ (G n)]
    [DirectSum.GSemiring G] [DirectSum.GAlgebra ℂ G] :
    (DirectSum ℕ G) ≃ₐ[ℂ] (DirectSum ℕ G) := by
  let fLin : DirectSum ℕ G →ₗ[ℂ] DirectSum ℕ G :=
    DirectSum.toModule ℂ ℕ (DirectSum ℕ G) (fun n => ((-1 : ℂ) ^ n) • DirectSum.lof ℂ ℕ G n)
  have hf_of : ∀ (n : ℕ) (x : G n),
      fLin (DirectSum.of G n x) = (-1 : ℂ) ^ n • DirectSum.of G n x := by
    intro n x
    change DirectSum.toModule ℂ ℕ (DirectSum ℕ G)
        (fun k => ((-1 : ℂ) ^ k) • DirectSum.lof ℂ ℕ G k) (DirectSum.lof ℂ ℕ G n x) = _
    rw [DirectSum.toModule_lof]
    rfl
  have hf_one : fLin 1 = 1 := by
    rw [DirectSum.one_def, hf_of]
    simp
  have hf_mul : ∀ x y : DirectSum ℕ G, fLin (x * y) = fLin x * fLin y := by
    intro x y
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]
    | of p a =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
      | of q b =>
        rw [DirectSum.of_mul_of, hf_of, hf_of, hf_of, smul_mul_smul_comm, pow_add,
          DirectSum.of_mul_of]
  have hf_commutes : ∀ c : ℂ, fLin (algebraMap ℂ (DirectSum ℕ G) c) =
      algebraMap ℂ (DirectSum ℕ G) c := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hf_one]
  let fAlg : (DirectSum ℕ G) →ₐ[ℂ] (DirectSum ℕ G) :=
    { toFun := fLin
      map_one' := hf_one
      map_mul' := hf_mul
      map_zero' := fLin.map_zero
      map_add' := fLin.map_add
      commutes' := hf_commutes }
  have hf_invol : fAlg.comp fAlg = AlgHom.id ℂ (DirectSum ℕ G) := by
    apply AlgHom.ext
    intro x
    change fLin (fLin x) = x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | of n a =>
      rw [hf_of, map_smul, hf_of, smul_smul, ← mul_pow]
      norm_num
  exact AlgEquiv.ofAlgHom fAlg fAlg hf_invol hf_invol

/-- Evaluation of `gradedParityAlgEquiv` on a homogeneous summand. -/
theorem gradedParityAlgEquiv_of (G : ℕ → Type*) [∀ n, AddCommGroup (G n)] [∀ n, Module ℂ (G n)]
    [DirectSum.GSemiring G] [DirectSum.GAlgebra ℂ G] (n : ℕ) (x : G n) :
    gradedParityAlgEquiv G (DirectSum.of G n x) = (-1 : ℂ) ^ n • DirectSum.of G n x := by
  change DirectSum.toModule ℂ ℕ (DirectSum ℕ G)
      (fun k => ((-1 : ℂ) ^ k) • DirectSum.lof ℂ ℕ G k) (DirectSum.lof ℂ ℕ G n x) = _
  rw [DirectSum.toModule_lof]
  rfl

/-- `gradedParityAlgEquiv` is an involution. -/
theorem gradedParityAlgEquiv_invol (G : ℕ → Type*) [∀ n, AddCommGroup (G n)] [∀ n, Module ℂ (G n)]
    [DirectSum.GSemiring G] [DirectSum.GAlgebra ℂ G] (x : DirectSum ℕ G) :
    gradedParityAlgEquiv G (gradedParityAlgEquiv G x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | of n a =>
    rw [gradedParityAlgEquiv_of, map_smul, gradedParityAlgEquiv_of, smul_smul, ← mul_pow]
    norm_num

/-! ### Negating the loop variable `z ↦ -z` on Borel loop cohomology -/

section LoopFlip

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The `ℂ`-algebra involution on `H^*_T(Y; ℂ)[z]` sending `z ↦ -z` and fixing `H^*_T(Y; ℂ)`. -/
def borelLoopNegateZ :
    BorelLoopCohomologyRing Y ℂ ≃ₐ[ℂ] BorelLoopCohomologyRing Y ℂ := by
  have hcomm : ∀ a : BorelCohomologyRing Y ℂ,
      Commute (Polynomial.C a) (-Polynomial.X : BorelLoopCohomologyRing Y ℂ) := by
    intro a
    exact (Polynomial.commute_X (Polynomial.C a)).symm.neg_right
  let fRing : BorelLoopCohomologyRing Y ℂ →+* BorelLoopCohomologyRing Y ℂ :=
    Polynomial.eval₂RingHom' Polynomial.C (-Polynomial.X) hcomm
  let fAlg : BorelLoopCohomologyRing Y ℂ →ₐ[ℂ] BorelLoopCohomologyRing Y ℂ :=
    { fRing with
      commutes' := fun c => by
        change Polynomial.eval₂ Polynomial.C (-Polynomial.X)
            (Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) c)) =
          Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) c)
        rw [Polynomial.eval₂_C] }
  have hC : ∀ a : BorelCohomologyRing Y ℂ, fAlg (Polynomial.C a) = Polynomial.C a := by
    intro a
    change Polynomial.eval₂ Polynomial.C (-Polynomial.X) (Polynomial.C a) = Polynomial.C a
    exact Polynomial.eval₂_C Polynomial.C (-Polynomial.X)
  have hX : fAlg Polynomial.X = -Polynomial.X := by
    change Polynomial.eval₂ Polynomial.C (-Polynomial.X) Polynomial.X = -Polynomial.X
    exact Polynomial.eval₂_X Polynomial.C (-Polynomial.X)
  have hinvol : fAlg.comp fAlg = AlgHom.id ℂ (BorelLoopCohomologyRing Y ℂ) := by
    apply AlgHom.ext
    intro p
    change fAlg (fAlg p) = p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, hX,
        map_mul, map_pow, hC, map_neg, hX, neg_neg]
  exact AlgEquiv.ofAlgHom fAlg fAlg hinvol hinvol

/-- `borelLoopNegateZ` fixes constant polynomials. -/
theorem borelLoopNegateZ_C (a : BorelCohomologyRing Y ℂ) :
    borelLoopNegateZ Y (Polynomial.C a) = Polynomial.C a := by
  change Polynomial.eval₂ Polynomial.C (-Polynomial.X) (Polynomial.C a) = Polynomial.C a
  exact Polynomial.eval₂_C Polynomial.C (-Polynomial.X)

/-- `borelLoopNegateZ` negates `Polynomial.X`. -/
theorem borelLoopNegateZ_X :
    borelLoopNegateZ Y Polynomial.X = -Polynomial.X := by
  change Polynomial.eval₂ Polynomial.C (-Polynomial.X) Polynomial.X = -Polynomial.X
  exact Polynomial.eval₂_X Polynomial.C (-Polynomial.X)

/-- `borelLoopNegateZ` is an involution. -/
theorem borelLoopNegateZ_invol (p : BorelLoopCohomologyRing Y ℂ) :
    borelLoopNegateZ Y (borelLoopNegateZ Y p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, borelLoopNegateZ_C,
      borelLoopNegateZ_X, map_mul, map_pow, borelLoopNegateZ_C, map_neg,
      borelLoopNegateZ_X, neg_neg]

/-- `borelLoopNegateZ` intertwines the `ℂ[λ, z]`-algebra map with `z ↦ -z`. -/
theorem borelLoopNegateZ_algebraMap (f : MvPolynomial Bool ℂ) :
    borelLoopNegateZ Y (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) f) =
      algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
        (MvPolynomial.aeval (fun i : Bool => if i then MvPolynomial.X i else -MvPolynomial.X i) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hC : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) (MvPolynomial.C c) =
        Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) c) := by
      change (borelLoopParamCenterHom Y ⟨borelLambda Y ℂ,
        Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y ℂ x).symm)⟩ (MvPolynomial.C c)).1 = _
      rw [borelLoopParamCenterHom_C]
    rw [MvPolynomial.aeval_C, hC]
    change borelLoopNegateZ Y (Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) c)) =
      algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) (MvPolynomial.C c)
    rw [hC, borelLoopNegateZ_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p b hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    cases b
    · have hX : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
          (MvPolynomial.X false) = Polynomial.X := by
        change (borelLoopParamCenterHom Y ⟨borelLambda Y ℂ,
          Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y ℂ x).symm)⟩
          (MvPolynomial.X false)).1 = _
        rw [borelLoopParamCenterHom_X_false]
      rw [MvPolynomial.aeval_X, ite_eq_right (fun h => absurd h Bool.false_ne_true),
        map_neg, hX, borelLoopNegateZ_X]
    · have hX : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
          (MvPolynomial.X true) = Polynomial.C (borelLambda Y ℂ) := by
        change (borelLoopParamCenterHom Y ⟨borelLambda Y ℂ,
          Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y ℂ x).symm)⟩
          (MvPolynomial.X true)).1 = _
        rw [borelLoopParamCenterHom_X_true]
      rw [MvPolynomial.aeval_X, ite_eq_left rfl, hX, borelLoopNegateZ_C]

/-- The `ℂ`-algebra involution on `LocalizedBorelLoopCohomology Y ℂ` sending `z ↦ -z` and fixing
`λ` and `H^*_T(Y; ℂ)`. -/
def localizedBorelLoopFlip :
    LocalizedBorelLoopCohomology Y ℂ ≃ₐ[ℂ] LocalizedBorelLoopCohomology Y ℂ := by
  let R := MvPolynomial Bool ℂ
  let P := BorelLoopCohomologyRing Y ℂ
  let L := LocalizedBorelLoopCohomology Y ℂ
  let σ : R →ₐ[ℂ] R :=
    MvPolynomial.aeval (fun i : Bool => if i then MvPolynomial.X i else -MvPolynomial.X i)
  let bil : A →ₛₗ[σ.toRingHom] (P →ₛₗ[σ.toRingHom] L) :=
    { toFun := fun a =>
        { toFun := fun p => homogeneousParameterNegateZ ℂ a ⊗ₜ[R] borelLoopNegateZ Y p
          map_add' := fun p₁ p₂ => by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun r p => by
            change homogeneousParameterNegateZ ℂ a ⊗ₜ[R]
                borelLoopNegateZ Y (algebraMap R P r * p) =
              σ r • (homogeneousParameterNegateZ ℂ a ⊗ₜ[R] borelLoopNegateZ Y p)
            rw [map_mul, borelLoopNegateZ_algebraMap, ← Algebra.smul_def,
              TensorProduct.tmul_smul] }
      map_add' := fun a₁ a₂ => by
        ext p
        change homogeneousParameterNegateZ ℂ (a₁ + a₂) ⊗ₜ[R] borelLoopNegateZ Y p =
          homogeneousParameterNegateZ ℂ a₁ ⊗ₜ[R] borelLoopNegateZ Y p +
            homogeneousParameterNegateZ ℂ a₂ ⊗ₜ[R] borelLoopNegateZ Y p
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun r a => by
        ext p
        rw [LinearMap.smul_apply]
        change homogeneousParameterNegateZ ℂ (r • a) ⊗ₜ[R] borelLoopNegateZ Y p =
          σ r • (homogeneousParameterNegateZ ℂ a ⊗ₜ[R] borelLoopNegateZ Y p)
        rw [Algebra.smul_def, map_mul, homogeneousParameterNegateZ_algebraMap]
        change (algebraMap R A (σ r) * homogeneousParameterNegateZ ℂ a) ⊗ₜ[R]
            borelLoopNegateZ Y p = _
        rw [← Algebra.smul_def, TensorProduct.smul_tmul'] }
  let fR : L →ₛₗ[σ.toRingHom] L := TensorProduct.lift bil
  have hf_tmul : ∀ (a : A) (p : P),
      fR (a ⊗ₜ[R] p) = homogeneousParameterNegateZ ℂ a ⊗ₜ[R] borelLoopNegateZ Y p :=
    fun a p => TensorProduct.lift.tmul a p
  have hf_one : fR 1 = 1 := by
    rw [Algebra.TensorProduct.one_def, hf_tmul, map_one, map_one, ← Algebra.TensorProduct.one_def]
  have hf_mul : ∀ u v : L, fR (u * v) = fR u * fR v := by
    intro u v
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ =>
      rw [add_mul, fR.map_add, fR.map_add, add_mul, hu₁, hu₂]
    | tmul a p =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ =>
        rw [mul_add, fR.map_add, fR.map_add, mul_add, hv₁, hv₂]
      | tmul b q =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hf_tmul, hf_tmul, hf_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul]
  have hf_commutes : ∀ c : ℂ, fR (algebraMap ℂ L c) = algebraMap ℂ L c := by
    intro c
    have h1 : algebraMap ℂ L c = algebraMap ℂ A c ⊗ₜ[R] (1 : P) := rfl
    rw [h1, hf_tmul, AlgEquiv.commutes, map_one]
  let fAlg : L →ₐ[ℂ] L :=
    { toFun := fR
      map_one' := hf_one
      map_mul' := hf_mul
      map_zero' := fR.map_zero
      map_add' := fR.map_add
      commutes' := hf_commutes }
  have hf_invol : fAlg.comp fAlg = AlgHom.id ℂ L := by
    apply AlgHom.ext
    intro u
    change fR (fR u) = u
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ =>
      rw [fR.map_add, fR.map_add, hu₁, hu₂]
    | tmul a p =>
      rw [hf_tmul, hf_tmul, borelLoopNegateZ_invol]
      have ha : homogeneousParameterNegateZ ℂ (homogeneousParameterNegateZ ℂ a) = a := by
        have hcomp : (homogeneousParameterNegateZ ℂ).toAlgHom.comp
            (homogeneousParameterNegateZ ℂ).toAlgHom = AlgHom.id ℂ A := by
          apply IsLocalization.algHom_ext
            (Submonoid.closure {f : MvPolynomial Bool ℂ | f ≠ 0 ∧ ∃ n, f.IsHomogeneous n})
          apply MvPolynomial.algHom_ext
          intro i
          change homogeneousParameterNegateZ ℂ
              (homogeneousParameterNegateZ ℂ (algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X i))) =
            algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X i)
          rw [homogeneousParameterNegateZ_algebraMap]
          cases i
          · simp only [MvPolynomial.aeval_X, Bool.false_eq_true, ↓reduceIte, map_neg,
              homogeneousParameterNegateZ_algebraMap, neg_neg]
          · simp only [MvPolynomial.aeval_X, ↓reduceIte, homogeneousParameterNegateZ_algebraMap]
        exact AlgHom.congr_fun hcomp a
      rw [ha]
  exact AlgEquiv.ofAlgHom fAlg fAlg hf_invol hf_invol

/-- Evaluation of `localizedBorelLoopFlip` on a pure tensor. -/
theorem localizedBorelLoopFlip_tmul (a : A) (p : BorelLoopCohomologyRing Y ℂ) :
    localizedBorelLoopFlip Y (a ⊗ₜ[MvPolynomial Bool ℂ] p) =
      homogeneousParameterNegateZ ℂ a ⊗ₜ[MvPolynomial Bool ℂ] borelLoopNegateZ Y p := by
  rfl

/-- `localizedBorelLoopFlip` is an involution. -/
theorem localizedBorelLoopFlip_invol (v : LocalizedBorelLoopCohomology Y ℂ) :
    localizedBorelLoopFlip Y (localizedBorelLoopFlip Y v) = v := by
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ hv₁ hv₂ => simp [map_add, hv₁, hv₂]
  | tmul a p =>
    rw [localizedBorelLoopFlip_tmul, localizedBorelLoopFlip_tmul, borelLoopNegateZ_invol]
    have ha : homogeneousParameterNegateZ ℂ (homogeneousParameterNegateZ ℂ a) = a := by
      have hcomp : (homogeneousParameterNegateZ ℂ).toAlgHom.comp
          (homogeneousParameterNegateZ ℂ).toAlgHom = AlgHom.id ℂ A := by
        apply IsLocalization.algHom_ext
          (Submonoid.closure {f : MvPolynomial Bool ℂ | f ≠ 0 ∧ ∃ n, f.IsHomogeneous n})
        apply MvPolynomial.algHom_ext
        intro i
        change homogeneousParameterNegateZ ℂ
            (homogeneousParameterNegateZ ℂ (algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X i))) =
          algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X i)
        rw [homogeneousParameterNegateZ_algebraMap]
        cases i
        · simp only [MvPolynomial.aeval_X, Bool.false_eq_true, ↓reduceIte, map_neg,
            homogeneousParameterNegateZ_algebraMap, neg_neg]
        · simp only [MvPolynomial.aeval_X, ↓reduceIte, homogeneousParameterNegateZ_algebraMap]
      exact AlgHom.congr_fun hcomp a
    rw [ha]

/-- `localizedBorelLoopFlip` is `homogeneousParameterNegateZ ℂ`-semilinear. -/
theorem localizedBorelLoopFlip_smul (a : A) (v : LocalizedBorelLoopCohomology Y ℂ) :
    localizedBorelLoopFlip Y (a • v) =
      homogeneousParameterNegateZ ℂ a • localizedBorelLoopFlip Y v := by
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ hv₁ hv₂ => simp [smul_add, map_add, hv₁, hv₂]
  | tmul b p =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, localizedBorelLoopFlip_tmul,
      localizedBorelLoopFlip_tmul, map_mul, TensorProduct.smul_tmul', smul_eq_mul]

/-- Action of `localizedBorelLoopFlip` on `borelLoopToRational`. -/
theorem localizedBorelLoopFlip_borelLoopToRational (p : BorelLoopCohomologyRing Y ℂ) :
    localizedBorelLoopFlip Y (borelLoopToRational Y p) =
      borelLoopToRational Y (borelLoopNegateZ Y p) := by
  rw [borelLoopToRational_apply, borelLoopToRational_apply, localizedBorelLoopFlip_tmul, map_one]

/-- `localizedBorelLoopFlip` commutes with `localizedBorelPullback`. -/
theorem localizedBorelLoopFlip_pullback {Y' : Type} [TopologicalSpace Y'] [MulAction ℂˣ Y']
    [ContinuousSMul ℂˣ Y'] (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (v : LocalizedBorelLoopCohomology Y' ℂ) :
    localizedBorelLoopFlip Y (localizedBorelPullback (R := ℂ) f hf v) =
      localizedBorelPullback (R := ℂ) f hf (localizedBorelLoopFlip Y' v) := by
  have hloop : ∀ p : BorelLoopCohomologyRing Y' ℂ,
      borelLoopNegateZ Y (borelLoopPullback (R := ℂ) f hf p) =
        borelLoopPullback (R := ℂ) f hf (borelLoopNegateZ Y' p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, borelLoopPullback_apply, Polynomial.map_C, Polynomial.map_X,
        borelLoopNegateZ_C, borelLoopNegateZ_X, map_neg]
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ hv₁ hv₂ => simp [map_add, hv₁, hv₂]
  | tmul a p =>
    rw [localizedBorelPullback_eq_lTensor, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      localizedBorelLoopFlip_tmul, localizedBorelLoopFlip_tmul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, hloop]

/-- For a trivial action, `localizedBorelLoopFlip` acts only on the parameter factor `A`. -/
theorem localizedBorelLoopFlip_trivialAction
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (a : A) (x : OrdinaryCohomologyRing Y ℂ) :
    localizedBorelLoopFlip Y (trivialActionLocalizedHom Y htriv (a ⊗ₜ[ℂ] x)) =
      trivialActionLocalizedHom Y htriv (homogeneousParameterNegateZ ℂ a ⊗ₜ[ℂ] x) := by
  rw [(trivialActionLocalizedHom_spec Y htriv).1, (trivialActionLocalizedHom_spec Y htriv).1,
    localizedBorelLoopFlip_tmul, borelLoopNegateZ_C]

end LoopFlip

/-! ### Degree-parity involution on ordinary, Borel, and localized Borel loop cohomology -/

/-- The degree-parity involution on `OrdinaryCohomologyRing F ℂ`. -/
def ordinaryCohomologyParity (F : Type) [TopologicalSpace F] :
    OrdinaryCohomologyRing F ℂ ≃ₐ[ℂ] OrdinaryCohomologyRing F ℂ :=
  gradedParityAlgEquiv (fun n : ℕ =>
    ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))

/-- Action of `ordinaryCohomologyParity` on a pure degree-`n` class. -/
theorem ordinaryCohomologyParity_of (F : Type) [TopologicalSpace F] (n : ℕ)
    (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) :
    ordinaryCohomologyParity F
        (DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) k : Type)) n x) =
      (-1 : ℂ) ^ n • DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) n x := by
  unfold ordinaryCohomologyParity
  exact gradedParityAlgEquiv_of (fun k : ℕ => ((TopCat.of F).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) n x

section BorelParity

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The degree-parity involution on `BorelCohomologyRing Y ℂ`. -/
def borelCohomologyParity :
    BorelCohomologyRing Y ℂ ≃ₐ[ℂ] BorelCohomologyRing Y ℂ :=
  gradedParityAlgEquiv (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type))

/-- Action of `borelCohomologyParity` on a pure degree-`k` class. -/
theorem borelCohomologyParity_of (k : ℕ)
    (x : borelCohomology (ModuleCat.of ℂ ℂ) Y k) :
    borelCohomologyParity Y
        (DirectSum.of (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y n : Type)) k x) =
      (-1 : ℂ) ^ k • DirectSum.of (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y n : Type))
        k x := by
  unfold borelCohomologyParity
  exact gradedParityAlgEquiv_of (fun n : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y n : Type)) k x

/-- `borelCohomologyParity` fixes `borelLambda`. -/
theorem borelCohomologyParity_lambda :
    borelCohomologyParity Y (borelLambda Y ℂ) = borelLambda Y ℂ := by
  obtain ⟨c, hc⟩ := borelLambda_degree_two Y ℂ
  rw [hc, borelCohomologyParity_of]
  norm_num

/-- The `ℂ[λ, z]`-algebra degree-parity involution on `BorelLoopCohomologyRing Y ℂ`. -/
def borelLoopParity :
    BorelLoopCohomologyRing Y ℂ ≃ₐ[MvPolynomial Bool ℂ] BorelLoopCohomologyRing Y ℂ := by
  let g : BorelLoopCohomologyRing Y ℂ →+* BorelLoopCohomologyRing Y ℂ :=
    Polynomial.mapRingHom (borelCohomologyParity Y).toRingHom
  let gAlg : BorelLoopCohomologyRing Y ℂ →ₐ[MvPolynomial Bool ℂ] BorelLoopCohomologyRing Y ℂ :=
    { g with
      commutes' := fun f => by
        change g (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) f) =
          algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) f
        induction f using MvPolynomial.induction_on with
        | C c =>
          have hC : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
              (MvPolynomial.C c) = Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) c) := by
            change (borelLoopParamCenterHom Y ⟨borelLambda Y ℂ,
              Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y ℂ x).symm)⟩
              (MvPolynomial.C c)).1 = _
            rw [borelLoopParamCenterHom_C]
          rw [hC]
          change Polynomial.map (borelCohomologyParity Y).toRingHom
              (Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) c)) = _
          rw [Polynomial.map_C]
          exact congrArg Polynomial.C ((borelCohomologyParity Y).commutes c)
        | add p q hp hq => rw [map_add, map_add, hp, hq]
        | mul_X p b hp =>
          rw [map_mul, map_mul, hp]
          congr 1
          cases b
          · have hX : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
                (MvPolynomial.X false) = Polynomial.X := by
              change (borelLoopParamCenterHom Y ⟨borelLambda Y ℂ,
                Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y ℂ x).symm)⟩
                (MvPolynomial.X false)).1 = _
              rw [borelLoopParamCenterHom_X_false]
            rw [hX]
            exact Polynomial.map_X _
          · have hX : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
                (MvPolynomial.X true) = Polynomial.C (borelLambda Y ℂ) := by
              change (borelLoopParamCenterHom Y ⟨borelLambda Y ℂ,
                Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y ℂ x).symm)⟩
                (MvPolynomial.X true)).1 = _
              rw [borelLoopParamCenterHom_X_true]
            rw [hX]
            change Polynomial.map (borelCohomologyParity Y).toRingHom
                (Polynomial.C (borelLambda Y ℂ)) = _
            rw [Polynomial.map_C]
            exact congrArg Polynomial.C (borelCohomologyParity_lambda Y) }
  have hinvol : gAlg.comp gAlg = AlgHom.id (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) := by
    apply AlgHom.ext
    intro p
    change Polynomial.map (borelCohomologyParity Y).toRingHom
        (Polynomial.map (borelCohomologyParity Y).toRingHom p) = p
    refine Polynomial.coeff_inj.mp (Finsupp.ext fun n => ?_)
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    unfold borelCohomologyParity
    exact gradedParityAlgEquiv_invol _ (p.coeff n)
  exact AlgEquiv.ofAlgHom gAlg gAlg hinvol hinvol

/-- `borelLoopParity` acts coefficientwise by `borelCohomologyParity`. -/
theorem borelLoopParity_apply (p : BorelLoopCohomologyRing Y ℂ) :
    borelLoopParity Y p = Polynomial.map (borelCohomologyParity Y).toRingHom p := by
  rfl

/-- The `A`-algebra degree-parity involution on `LocalizedBorelLoopCohomology Y ℂ`. -/
def localizedBorelLoopParity :
    LocalizedBorelLoopCohomology Y ℂ ≃ₐ[A] LocalizedBorelLoopCohomology Y ℂ := by
  let f : LocalizedBorelLoopCohomology Y ℂ →ₐ[A] LocalizedBorelLoopCohomology Y ℂ :=
    Algebra.TensorProduct.map (AlgHom.id A A) (borelLoopParity Y).toAlgHom
  have hinvol : f.comp f = AlgHom.id A (LocalizedBorelLoopCohomology Y ℂ) := by
    apply AlgHom.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ => simp [map_add, hv₁, hv₂]
    | tmul a p =>
      change (a ⊗ₜ[MvPolynomial Bool ℂ] borelLoopParity Y (borelLoopParity Y p)) =
        a ⊗ₜ[MvPolynomial Bool ℂ] p
      rw [borelLoopParity_apply, borelLoopParity_apply]
      congr 1
      refine Polynomial.coeff_inj.mp (Finsupp.ext fun n => ?_)
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      unfold borelCohomologyParity
      exact gradedParityAlgEquiv_invol _ (p.coeff n)
  exact AlgEquiv.ofAlgHom f f hinvol hinvol

/-- Evaluation of `localizedBorelLoopParity` on a pure tensor. -/
theorem localizedBorelLoopParity_tmul (a : A) (p : BorelLoopCohomologyRing Y ℂ) :
    localizedBorelLoopParity Y (a ⊗ₜ[MvPolynomial Bool ℂ] p) =
      a ⊗ₜ[MvPolynomial Bool ℂ] borelLoopParity Y p := by
  rfl

/-- `localizedBorelLoopParity` is an involution. -/
theorem localizedBorelLoopParity_invol (v : LocalizedBorelLoopCohomology Y ℂ) :
    localizedBorelLoopParity Y (localizedBorelLoopParity Y v) = v := by
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ hv₁ hv₂ => simp [map_add, hv₁, hv₂]
  | tmul a p =>
    rw [localizedBorelLoopParity_tmul, localizedBorelLoopParity_tmul, borelLoopParity_apply,
      borelLoopParity_apply]
    congr 1
    refine Polynomial.coeff_inj.mp (Finsupp.ext fun n => ?_)
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    unfold borelCohomologyParity
    exact gradedParityAlgEquiv_invol _ (p.coeff n)

/-- `localizedBorelLoopParity` commutes with `localizedBorelPullback`. -/
theorem localizedBorelLoopParity_pullback {Y' : Type} [TopologicalSpace Y'] [MulAction ℂˣ Y']
    [ContinuousSMul ℂˣ Y'] (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (v : LocalizedBorelLoopCohomology Y' ℂ) :
    localizedBorelLoopParity Y (localizedBorelPullback (R := ℂ) f hf v) =
      localizedBorelPullback (R := ℂ) f hf (localizedBorelLoopParity Y' v) := by
  have hcoh : ∀ a : BorelCohomologyRing Y' ℂ,
      borelCohomologyParity Y (borelCohomologyRingPullback (R := ℂ) f hf a) =
        borelCohomologyRingPullback (R := ℂ) f hf (borelCohomologyParity Y' a) := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ => simp [map_add, ha₁, ha₂]
    | of k x =>
      have hpb := borelCohomologyRingPullback_apply_of (R := ℂ) f hf k x
      simp only [DirectSum.lof_eq_of] at hpb
      rw [hpb, borelCohomologyParity_of, borelCohomologyParity_of, map_smul, hpb]
  have hloop : ∀ p : BorelLoopCohomologyRing Y' ℂ,
      borelLoopParity Y (borelLoopPullback (R := ℂ) f hf p) =
        borelLoopPullback (R := ℂ) f hf (borelLoopParity Y' p) := by
    intro p
    refine Polynomial.coeff_inj.mp (Finsupp.ext fun n => ?_)
    rw [borelLoopParity_apply, borelLoopPullback_apply, borelLoopPullback_apply,
      borelLoopParity_apply, Polynomial.coeff_map, Polynomial.coeff_map,
      Polynomial.coeff_map, Polynomial.coeff_map]
    exact hcoh (p.coeff n)
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ hv₁ hv₂ => simp [map_add, hv₁, hv₂]
  | tmul a p =>
    rw [localizedBorelPullback_eq_lTensor, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      localizedBorelLoopParity_tmul, localizedBorelLoopParity_tmul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, hloop]

/-- For a trivial action, `localizedBorelLoopParity` matches `ordinaryCohomologyParity` on the
ordinary cohomology factor. -/
theorem localizedBorelLoopParity_trivialAction
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (a : A) (x : OrdinaryCohomologyRing Y ℂ) :
    localizedBorelLoopParity Y (trivialActionLocalizedHom Y htriv (a ⊗ₜ[ℂ] x)) =
      trivialActionLocalizedHom Y htriv (a ⊗ₜ[ℂ] ordinaryCohomologyParity Y x) := by
  have hord : ∀ y : OrdinaryCohomologyRing Y ℂ,
      borelCohomologyParity Y (ordinaryToBorelCohomology Y htriv y) =
        ordinaryToBorelCohomology Y htriv (ordinaryCohomologyParity Y y) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
    | of k u =>
      have hof := ordinaryToBorelCohomology_apply_of Y htriv k u
      rw [hof, ordinaryCohomologyParity_of, map_smul, hof]
      exact borelCohomologyParity_of Y k _
  rw [(trivialActionLocalizedHom_spec Y htriv).1, (trivialActionLocalizedHom_spec Y htriv).1,
    localizedBorelLoopParity_tmul, borelLoopParity_apply, Polynomial.map_C]
  exact congrArg (fun b => a ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C b) (hord x)

/-- On any homogeneous class of degree `d`, `localizedBorelLoopParity` acts by `+1` if `d` is even
and `-1` if `d` is odd. -/
theorem localizedBorelLoopParity_of_mem_degree (d : ℤ)
    (v : LocalizedBorelLoopCohomology Y ℂ) (hv : v ∈ localizedBorelLoopDegree Y ℂ d) :
    localizedBorelLoopParity Y v = if Even d then v else -v := by
  classical
  let target : Submodule ℂ (LocalizedBorelLoopCohomology Y ℂ) :=
    { carrier := {w | localizedBorelLoopParity Y w = if Even d then w else -w}
      add_mem' := fun {u w} hu hw => by
        change localizedBorelLoopParity Y (u + w) = _
        rw [map_add, hu, hw]
        split_ifs <;> abel
      zero_mem' := by
        change localizedBorelLoopParity Y 0 = _
        rw [map_zero]
        split_ifs <;> simp
      smul_mem' := fun c u hu => by
        change localizedBorelLoopParity Y (c • u) = _
        have hsm : localizedBorelLoopParity Y (c • u) = c • localizedBorelLoopParity Y u :=
          map_smul ((localizedBorelLoopParity Y).restrictScalars ℂ) c u
        rw [hsm, hu]
        split_ifs <;> simp }
  change v ∈ target
  refine Submodule.span_le.mpr ?_ hv
  rintro _ ⟨p, n, s, m, hp, -, hdeg, rfl⟩
  change localizedBorelLoopParity Y (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p) = _
  rw [localizedBorelLoopParity_tmul]
  have hparity : Even d ↔ Even n := by
    rw [← hdeg]
    constructor
    · rintro ⟨t, ht⟩
      have hne : (n : ℤ) = 2 * (t + m) := by omega
      refine ⟨(t + m).toNat, ?_⟩
      omega
    · rintro ⟨t, ht⟩
      refine ⟨(t : ℤ) - m, ?_⟩
      omega
  have hp_par : borelLoopParity Y p = if Even n then p else -p := by
    rw [borelLoopParity_apply]
    refine Polynomial.coeff_inj.mp (Finsupp.ext fun k => ?_)
    rw [Polynomial.coeff_map]
    have hcoeff : ∀ c : BorelCohomologyRing Y ℂ,
        (∀ j, j + 2 * k ≠ n → c j = 0) →
        borelCohomologyParity Y c = if Even n then c else -c := by
      intro c hc
      rw [← DirectSum.sum_support_of c]
      rw [map_sum]
      split_ifs with heven
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j + 2 * k = n := by
          by_contra hne
          exact (DFinsupp.mem_support_toFun c j).mp hj (hc j hne)
        have hj_even : Even j := by
          rcases heven with ⟨t, ht⟩
          refine ⟨t - k, ?_⟩
          omega
        rw [borelCohomologyParity_of, hj_even.neg_one_pow, one_smul]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j + 2 * k = n := by
          by_contra hne
          exact (DFinsupp.mem_support_toFun c j).mp hj (hc j hne)
        have hj_odd : Odd j := by
          rw [Nat.odd_iff]
          have hn_odd : n % 2 = 1 := by
            rw [Nat.even_iff] at heven
            omega
          omega
        rw [borelCohomologyParity_of, hj_odd.neg_one_pow, neg_one_smul]
    have hres := hcoeff (p.coeff k) (fun j hj => hp k j hj)
    split_ifs at hres ⊢
    · exact hres
    · rw [Polynomial.coeff_neg]; exact hres
  rw [hp_par]
  by_cases hd : Even d
  · have hn : Even n := hparity.mp hd
    simp [hd, hn]
  · have hn : ¬ Even n := fun h => hd (hparity.mpr h)
    simp [hd, hn, TensorProduct.tmul_neg]

end BorelParity

/-! ### Complex integration on compact oriented manifolds and localized Borel cohomology -/

section ComplexIntegral

variable (F : Type) [TopologicalSpace F] [T2Space F]
  (b : ℕ) [ChartedSpace (Fin b → ℝ) F] [CompactSpace F]
  (o : TauCeti.HomologicalOrientation F (Fin b → ℝ) b)

/-- Ordinary complex integration `H^*(F; ℂ) →ₗ[ℂ] ℂ` on a compact oriented `b`-manifold:
extract the degree-`b` component and evaluate it on the complex fundamental class via the
singular Kronecker pairing. -/
def ordinaryComplexIntegral : OrdinaryCohomologyRing F ℂ →ₗ[ℂ] ℂ :=
  let fund := coefficientFundamentalClass ℂ b F o
  let evaluate : (Homology ℂ (TopCat.of F) b ⟶ ModuleCat.of ℂ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => f.hom fund
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let trace := evaluate.comp ((TopCat.of F).singularKronecker
    (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ b)
  trace.comp (DirectSum.component ℂ ℕ (fun j =>
    ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) b)

/-- Evaluation of `ordinaryComplexIntegral` on a top-degree class. -/
theorem ordinaryComplexIntegral_of_eq
    (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b) :
    ordinaryComplexIntegral F b o
        (DirectSum.of (fun j => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) j : Type)) b x) =
      ((TopCat.of F).singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ b x).hom
        (coefficientFundamentalClass ℂ b F o) := by
  change ((TopCat.of F).singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ b
      ((DirectSum.of (fun j => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) j : Type)) b x) b)).hom (coefficientFundamentalClass ℂ b F o) = _
  rw [DirectSum.of_eq_same]

/-- `ordinaryComplexIntegral` vanishes on classes of degree other than `b`. -/
theorem ordinaryComplexIntegral_of_ne {k : ℕ} (hk : k ≠ b)
    (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :
    ordinaryComplexIntegral F b o
        (DirectSum.of (fun j => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) j : Type)) k x) = 0 := by
  change ((TopCat.of F).singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ b
      ((DirectSum.of (fun j => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) j : Type)) k x) b)).hom (coefficientFundamentalClass ℂ b F o) = 0
  rw [DirectSum.of_eq_of_ne (β := fun j => ((TopCat.of F).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) k b x hk.symm, map_zero]
  rfl

/-- On an even-dimensional compact oriented manifold, `ordinaryComplexIntegral` is invariant under
the degree-parity involution. -/
theorem ordinaryComplexIntegral_parity_of_even (hb : Even b) (x : OrdinaryCohomologyRing F ℂ) :
    ordinaryComplexIntegral F b o (ordinaryCohomologyParity F x) =
      ordinaryComplexIntegral F b o x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | of k u =>
    rw [ordinaryCohomologyParity_of, map_smul]
    by_cases hk : k = b
    · subst hk
      rw [hb.neg_one_pow, one_smul]
    · rw [ordinaryComplexIntegral_of_ne F b o hk u, smul_zero]

/-- Poincaré duality nondegeneracy for `ordinaryComplexIntegral`: if `∫_F x * y = 0` for every
`y ∈ H^*(F; ℂ)`, then `x = 0`. -/
theorem ordinaryComplexIntegral_nondegenerate (x : OrdinaryCohomologyRing F ℂ)
    (hx : ∀ y : OrdinaryCohomologyRing F ℂ, ordinaryComplexIntegral F b o (x * y) = 0) :
    x = 0 := by
  classical
  ext p
  by_cases hpb : p ≤ b
  · let q := b - p
    have hpq : p + q = b := Nat.add_sub_cancel' hpb
    let μ := coefficientFundamentalClass ℂ b F o
    let capVal : Homology ℂ (TopCat.of F) q :=
      (TopCat.of F).singularCapLinearMap ℂ hpq μ (x p)
    have hcap_zero : capVal = 0 := by
      by_contra hne
      have hnotmem : capVal ∉ (⊥ : Submodule ℂ (Homology ℂ (TopCat.of F) q)) := by
        simpa [Submodule.mem_bot] using hne
      obtain ⟨φ, hφ, -⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnotmem inferInstance
      let φHom : Homology ℂ (TopCat.of F) q ⟶ ModuleCat.of ℂ ℂ := ModuleCat.ofHom φ
      obtain ⟨β, hβ⟩ := (TopCat.singularKronecker_bijective (TopCat.of F) ℂ q).surjective φHom
      have hzero := hx (DirectSum.of (fun j => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) q β)
      have hmul : ordinaryComplexIntegral F b o
            (x * DirectSum.of (fun j => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) j : Type)) q β) =
          (TopCat.of F).singularCupPairing ℂ hpq μ (x p) β := by
        conv_lhs => rw [← DirectSum.sum_support_of x]
        rw [Finset.sum_mul, map_sum]
        have hterm : ∀ k ∈ x.support,
            ordinaryComplexIntegral F b o
              (DirectSum.of (fun j => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) j : Type)) k (x k) *
                DirectSum.of (fun j => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                  (ModuleCat.of ℂ ℂ) j : Type)) q β) =
              if k = p then (TopCat.of F).singularCupPairing ℂ hpq μ (x p) β else 0 := by
          intro k _
          rw [ordinaryCohomologyRing_of_mul_of F rfl (x k) β]
          split_ifs with hkp
          · subst hkp
            have hcup : DirectSum.of (fun j => ((TopCat.of F).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) (k + q)
                ((TopCat.of F).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
                  (λ_ (ModuleCat.of ℂ ℂ)).hom k q (k + q) rfl (x k) β) =
                DirectSum.of (fun j => ((TopCat.of F).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) b
                ((TopCat.of F).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
                  (λ_ (ModuleCat.of ℂ ℂ)).hom k q b hpq (x k) β) := by
              rw [← ordinaryCohomologyRing_of_mul_of F rfl (x k) β,
                ← ordinaryCohomologyRing_of_mul_of F hpq (x k) β]
            rw [hcup, ordinaryComplexIntegral_of_eq, TopCat.singularCupPairing_apply]
            rfl
          · have hne_b : k + q ≠ b := by omega
            exact ordinaryComplexIntegral_of_ne F b o hne_b _
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hp_mem
        · rfl
        · have hxp : x p = 0 := by
            by_contra hnz
            exact hp_mem ((DFinsupp.mem_support_toFun x p).mpr hnz)
          rw [hxp, map_zero, LinearMap.zero_apply]
      rw [hmul, TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap] at hzero
      change ((TopCat.of F).singularKronecker ℂ q β).hom capVal = 0 at hzero
      rw [hβ] at hzero
      exact hφ hzero
    have hinj := (tauCap_capFundamentalClass_bijective (K := ℂ) (M := F) p q hpq o).injective
    apply hinj
    change (TopCat.singularCap (TopCat.of F) ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv
      (λ_ (𝟙_ (ModuleCat ℂ))).hom p q b hpq (x p)).hom μ =
      (TopCat.singularCap (TopCat.of F) ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv
      (λ_ (𝟙_ (ModuleCat ℂ))).hom p q b hpq 0).hom μ
    rw [map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [← TopCat.singularCapLinearMap_apply]
    exact hcap_zero
  · exact cohomology_eq_zero_of_gt (K := ℂ) b (by omega) (x p)

/-- Localized complex Borel integration `H^*_{T×ℂˣ}(F)_loc →ₗ[A] A` on a compact oriented
`b`-manifold `F` with trivial `ℂˣ`-action, transporting `ordinaryComplexIntegral` along
`trivialActionLocalizedEquiv`. -/
def localizedComplexBorelIntegral
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (fixed : ∀ (t : ℂˣ) (x : F), t • x = x) :
    LocalizedBorelLoopCohomology F ℂ →ₗ[A] A :=
  ((TensorProduct.AlgebraTensorModule.rid ℂ A A).toLinearMap.comp
    ((ordinaryComplexIntegral F b o).baseChange A)).comp
    (trivialActionLocalizedEquiv F fixed).symm.toLinearMap

/-- Evaluation of `localizedComplexBorelIntegral` on a pure tensor in the trivial-action
Künneth presentation. -/
theorem localizedComplexBorelIntegral_trivialAction
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (fixed : ∀ (t : ℂˣ) (x : F), t • x = x)
    (a : A) (x : OrdinaryCohomologyRing F ℂ) :
    localizedComplexBorelIntegral F b o fixed (trivialActionLocalizedHom F fixed (a ⊗ₜ[ℂ] x)) =
      a * algebraMap ℂ A (ordinaryComplexIntegral F b o x) := by
  have he : trivialActionLocalizedHom F fixed (a ⊗ₜ[ℂ] x) =
      trivialActionLocalizedEquiv F fixed (a ⊗ₜ[ℂ] x) :=
    ((trivialActionLocalizedHom_spec F fixed).2.1 _).symm
  rw [he]
  change (TensorProduct.AlgebraTensorModule.rid ℂ A A)
      (((ordinaryComplexIntegral F b o).baseChange A)
        ((trivialActionLocalizedEquiv F fixed).symm
          (trivialActionLocalizedEquiv F fixed (a ⊗ₜ[ℂ] x)))) = _
  rw [AlgEquiv.symm_apply_apply]
  change (TensorProduct.AlgebraTensorModule.rid ℂ A A) (a ⊗ₜ[ℂ] ordinaryComplexIntegral F b o x) = _
  rw [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]

/-- Translation compatibility (step 2c): translating `λ ↦ λ - k z` on a fixed component translates
its localized complex Borel integral by `homogeneousParameterTranslationAlgEquiv ℂ k`. -/
theorem localizedComplexBorelIntegral_translate
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (fixed : ∀ (t : ℂˣ) (x : F), t • x = x)
    (k : ℤ) (u : LocalizedBorelLoopCohomology F ℂ) :
    localizedComplexBorelIntegral F b o fixed (localizedBorelTranslate F fixed k u) =
      homogeneousParameterTranslationAlgEquiv ℂ k (localizedComplexBorelIntegral F b o fixed u) := by
  obtain ⟨y, rfl⟩ := (trivialActionLocalizedEquiv F fixed).surjective u
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  | tmul a x =>
    rw [(trivialActionLocalizedHom_spec F fixed).2.2.1 k a x,
      (trivialActionLocalizedHom_spec F fixed).2.1,
      (trivialActionLocalizedHom_spec F fixed).2.1,
      localizedComplexBorelIntegral_trivialAction,
      localizedComplexBorelIntegral_trivialAction,
      map_mul, AlgEquiv.commutes]

/-- Negating `z ↦ -z` on a fixed component negates `z ↦ -z` on its localized complex Borel
integral. -/
theorem localizedComplexBorelIntegral_flip
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (fixed : ∀ (t : ℂˣ) (x : F), t • x = x)
    (u : LocalizedBorelLoopCohomology F ℂ) :
    localizedComplexBorelIntegral F b o fixed (localizedBorelLoopFlip F u) =
      homogeneousParameterNegateZ ℂ (localizedComplexBorelIntegral F b o fixed u) := by
  obtain ⟨y, rfl⟩ := (trivialActionLocalizedEquiv F fixed).surjective u
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  | tmul a x =>
    rw [(trivialActionLocalizedHom_spec F fixed).2.1,
      localizedBorelLoopFlip_trivialAction F fixed a x,
      localizedComplexBorelIntegral_trivialAction,
      localizedComplexBorelIntegral_trivialAction,
      map_mul, AlgEquiv.commutes]

/-- On an even-dimensional compact oriented manifold with trivial action,
`localizedComplexBorelIntegral` is invariant under `localizedBorelLoopParity`. -/
theorem localizedComplexBorelIntegral_parity_of_even
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (fixed : ∀ (t : ℂˣ) (x : F), t • x = x)
    (hb : Even b) (u : LocalizedBorelLoopCohomology F ℂ) :
    localizedComplexBorelIntegral F b o fixed (localizedBorelLoopParity F u) =
      localizedComplexBorelIntegral F b o fixed u := by
  obtain ⟨y, rfl⟩ := (trivialActionLocalizedEquiv F fixed).surjective u
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  | tmul a x =>
    rw [(trivialActionLocalizedHom_spec F fixed).2.1,
      localizedBorelLoopParity_trivialAction F fixed a x,
      localizedComplexBorelIntegral_trivialAction,
      localizedComplexBorelIntegral_trivialAction,
      ordinaryComplexIntegral_parity_of_even F b o hb x]

/-- Nondegeneracy of the cup-product pairing for `localizedComplexBorelIntegral` on a compact
oriented manifold with trivial `ℂˣ`-action. -/
theorem localizedComplexBorelIntegral_nondegenerate
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (fixed : ∀ (t : ℂˣ) (x : F), t • x = x)
    (u : LocalizedBorelLoopCohomology F ℂ)
    (hu : ∀ v : LocalizedBorelLoopCohomology F ℂ,
      localizedComplexBorelIntegral F b o fixed (u * v) = 0) :
    u = 0 := by
  classical
  let H := OrdinaryCohomologyRing F ℂ
  let e := trivialActionLocalizedEquiv F fixed
  let w : A ⊗[ℂ] H := e.symm u
  suffices hw : w = 0 by
    apply e.symm.injective
    simpa [w] using hw
  let bas := Module.Basis.ofVectorSpace ℂ A
  let coordEquiv : (A ⊗[ℂ] H) ≃ₗ[ℂ] (Module.Basis.ofVectorSpaceIndex ℂ A →₀ (ℂ ⊗[ℂ] H)) :=
    (bas.repr.rTensor H).trans (TensorProduct.finsuppLeft ℂ ℂ ℂ H _)
  apply coordEquiv.injective
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply]
  apply (TensorProduct.lid ℂ H).injective
  rw [map_zero]
  let φ : A →ₗ[ℂ] ℂ := bas.coord i
  let xφ : H := (TensorProduct.lid ℂ H) (coordEquiv w i)
  change xφ = 0
  have hxφ_eq : xφ = (TensorProduct.lid ℂ H) (φ.rTensor H w) := by
    dsimp only [xφ, coordEquiv, φ]
    rw [LinearEquiv.trans_apply, TensorProduct.finsuppLeft_apply]
    have hcomp : ((Finsupp.lapply i).rTensor H).comp (bas.repr.toLinearMap.rTensor H) =
        (bas.coord i).rTensor H := by
      rw [← LinearMap.rTensor_comp]
      rfl
    exact congrArg (TensorProduct.lid ℂ H) (LinearMap.congr_fun hcomp w)
  apply ordinaryComplexIntegral_nondegenerate F b o xφ
  intro y
  have h0 : φ (localizedComplexBorelIntegral F b o fixed (u * e (1 ⊗ₜ[ℂ] y))) = 0 := by
    rw [hu (e (1 ⊗ₜ[ℂ] y)), map_zero]
  have heval : ∀ t : A ⊗[ℂ] H,
      φ (localizedComplexBorelIntegral F b o fixed (e t * e (1 ⊗ₜ[ℂ] y))) =
        ordinaryComplexIntegral F b o ((TensorProduct.lid ℂ H) (φ.rTensor H t) * y) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ =>
      simp only [map_add, add_mul, ht₁, ht₂]
    | tmul a x =>
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        (trivialActionLocalizedHom_spec F fixed).2.1,
        localizedComplexBorelIntegral_trivialAction,
        mul_comm, ← Algebra.smul_def, map_smul,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_mul_assoc, map_smul,
        smul_eq_mul, smul_eq_mul, mul_comm]
  have hres := heval w
  rw [AlgEquiv.apply_symm_apply] at hres
  rw [hxφ_eq, ← hres]
  exact h0

end ComplexIntegral

end HodgeAtoms
