module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.unipotent_characteristic_polynomial.graded_free_scalar_charpoly
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite

public section

open DirectSum Finset Module Polynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable {K : ℕ}
variable {H : Fin (K + 1) → Type*}
variable [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
variable [∀ k, FiniteDimensional ℂ (H k)]
variable (W : ∀ k, Submodule ℂ (H k))

/- The finite graded direct sums are distributed across extension of scalars.
   The map `incl` is the scalar extension of the graded subspace inclusion. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.unipotent_characteristic_polynomial"]
theorem unipotent_characteristic_polynomial (u : R) :
    letI : ∀ k, AddCommMonoid (R ⊗[ℂ] H k) := fun _k => AddCommGroup.toAddCommMonoid
    letI : ∀ k, Module R (R ⊗[ℂ] H k) := fun _k => inferInstance
    letI : ∀ k, AddCommGroup (R ⊗[ℂ] H k) := fun _k => inferInstance
    letI : ∀ k, AddCommMonoid (R ⊗[ℂ] W k) := fun _k => AddCommGroup.toAddCommMonoid
    letI : ∀ k, Module R (R ⊗[ℂ] W k) := fun _k => inferInstance
    letI : ∀ k, AddCommGroup (R ⊗[ℂ] W k) := fun _k => inferInstance
    letI : AddCommMonoid (⨁ k, R ⊗[ℂ] H k) := AddCommGroup.toAddCommMonoid
    letI : Module R (⨁ k, R ⊗[ℂ] H k) := inferInstance
    letI : AddCommGroup (⨁ k, R ⊗[ℂ] H k) := inferInstance
    letI : AddCommMonoid (⨁ k, R ⊗[ℂ] W k) := AddCommGroup.toAddCommMonoid
    letI : Module R (⨁ k, R ⊗[ℂ] W k) := inferInstance
    letI : AddCommGroup (⨁ k, R ⊗[ℂ] W k) := inferInstance
    let incl : (⨁ k, R ⊗[ℂ] W k) →ₗ[R] (⨁ k, R ⊗[ℂ] H k) :=
      DirectSum.lmap (fun k => (W k).subtype.baseChange R)
    letI : ∀ _k, Module.Free R (R ⊗[ℂ] W _k) := fun _k =>
      Module.Free.of_basis ((Module.Free.chooseBasis ℂ (W _k)).baseChange R)
    letI : ∀ _k, Module.Finite R (R ⊗[ℂ] W _k) := fun _k =>
      Module.Finite.of_basis ((Module.Free.chooseBasis ℂ (W _k)).baseChange R)
    letI : Module.Free R (⨁ k, R ⊗[ℂ] W k) :=
      Module.Free.directSum R (fun k => R ⊗[ℂ] W k)
    letI : Module.Finite R (⨁ k, R ⊗[ℂ] W k) := inferInstance
    ∀ (φ : (⨁ k, R ⊗[ℂ] H k) →ₗ[R] (⨁ k, R ⊗[ℂ] H k)),
      (∀ x : ⨁ k, R ⊗[ℂ] W k, φ (incl x) ∈ LinearMap.range incl) →
      (∀ k j : Fin (K + 1), j ≤ k → ∀ x : R ⊗[ℂ] H k,
        DirectSum.component R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) j
          ((φ - u • (LinearMap.id : (⨁ k, R ⊗[ℂ] H k) →ₗ[R] (⨁ k, R ⊗[ℂ] H k)))
            (DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) k x)) = 0) →
      (∃ ψ : (⨁ k, R ⊗[ℂ] W k) →ₗ[R] (⨁ k, R ⊗[ℂ] W k),
        (∀ x : ⨁ k, R ⊗[ℂ] W k, incl (ψ x) = φ (incl x)) ∧
        ψ.charpoly = (Polynomial.X - Polynomial.C u) ^ Module.finrank ℂ (⨁ k, W k)) ∧
      (∀ (a m : ℕ), 3 ≤ a →
        let f : Polynomial R := (Polynomial.X - Polynomial.C u) ^ a
        let g : Polynomial R := (Polynomial.X - Polynomial.C u) ^ m
        g ∣ f ^ m ∧
          g ∣ (Polynomial.derivative f) ^ m ∧
          g ∣ (Polynomial.derivative (Polynomial.derivative f)) ^ m) := by
  classical
  intro incl φ hInv hRaise
  let partA : PLift (
      letI : ∀ k, AddCommMonoid (R ⊗[ℂ] H k) := fun _k => AddCommGroup.toAddCommMonoid
      letI : ∀ k, Module R (R ⊗[ℂ] H k) := fun _k => inferInstance
      letI : ∀ k, AddCommGroup (R ⊗[ℂ] H k) := fun _k => inferInstance
      letI : ∀ k, AddCommMonoid (R ⊗[ℂ] W k) := fun _k => AddCommGroup.toAddCommMonoid
      letI : ∀ k, Module R (R ⊗[ℂ] W k) := fun _k => inferInstance
      letI : ∀ k, AddCommGroup (R ⊗[ℂ] W k) := fun _k => inferInstance
      letI : AddCommMonoid (⨁ k, R ⊗[ℂ] H k) := AddCommGroup.toAddCommMonoid
      letI : Module R (⨁ k, R ⊗[ℂ] H k) := inferInstance
      letI : AddCommGroup (⨁ k, R ⊗[ℂ] H k) := inferInstance
      letI : AddCommMonoid (⨁ k, R ⊗[ℂ] W k) := AddCommGroup.toAddCommMonoid
      letI : Module R (⨁ k, R ⊗[ℂ] W k) := inferInstance
      letI : AddCommGroup (⨁ k, R ⊗[ℂ] W k) := inferInstance
      letI : ∀ _k, Module.Free R (R ⊗[ℂ] W _k) := fun _k =>
        Module.Free.of_basis ((Module.Free.chooseBasis ℂ (W _k)).baseChange R)
      letI : ∀ _k, Module.Finite R (R ⊗[ℂ] W _k) := fun _k =>
        Module.Finite.of_basis ((Module.Free.chooseBasis ℂ (W _k)).baseChange R)
      letI : Module.Free R (⨁ k, R ⊗[ℂ] W k) :=
        Module.Free.directSum R (fun k => R ⊗[ℂ] W k)
      letI : Module.Finite R (⨁ k, R ⊗[ℂ] W k) := inferInstance
      ∃ ψ : (⨁ k, R ⊗[ℂ] W k) →ₗ[R] (⨁ k, R ⊗[ℂ] W k),
        (∀ x : ⨁ k, R ⊗[ℂ] W k, incl (ψ x) = φ (incl x)) ∧
        ψ.charpoly = (Polynomial.X - Polynomial.C u) ^ Module.finrank ℂ (⨁ k, W k)) := by
    letI : ∀ k, AddCommMonoid (R ⊗[ℂ] H k) := fun k => AddCommGroup.toAddCommMonoid
    letI : ∀ k, Module R (R ⊗[ℂ] H k) := fun k => inferInstance
    letI : ∀ k, AddCommGroup (R ⊗[ℂ] H k) := fun k => inferInstance
    letI : ∀ k, AddCommMonoid (R ⊗[ℂ] W k) := fun k => AddCommGroup.toAddCommMonoid
    letI : ∀ k, Module R (R ⊗[ℂ] W k) := fun k => inferInstance
    letI : ∀ k, AddCommGroup (R ⊗[ℂ] W k) := fun k => inferInstance
    letI : AddCommMonoid (⨁ k, R ⊗[ℂ] H k) := AddCommGroup.toAddCommMonoid
    letI : Module R (⨁ k, R ⊗[ℂ] H k) := inferInstance
    letI : AddCommGroup (⨁ k, R ⊗[ℂ] H k) := inferInstance
    letI : AddCommMonoid (⨁ k, R ⊗[ℂ] W k) := AddCommGroup.toAddCommMonoid
    letI : Module R (⨁ k, R ⊗[ℂ] W k) := inferInstance
    letI : AddCommGroup (⨁ k, R ⊗[ℂ] W k) := inferInstance
    refine ⟨?_⟩
    let inclMap : (⨁ k, R ⊗[ℂ] W k) →ₗ[R] (⨁ k, R ⊗[ℂ] H k) :=
      incl
    have hInvMap : ∀ x : ⨁ k, R ⊗[ℂ] W k, φ (inclMap x) ∈ LinearMap.range inclMap := by
      simpa [inclMap] using hInv
    have hinj_k (k : Fin (K + 1)) :
        Function.Injective ((W k).subtype.baseChange R) := by
      let f : (W k) →ₗ[ℂ] H k := (W k).subtype
      have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr Subtype.val_injective
      obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
      have hleft : (g.baseChange R).comp (f.baseChange R) = LinearMap.id := by
        rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
      intro x y hxy
      have hxy' := congrArg (g.baseChange R) hxy
      have hleftx (z : R ⊗[ℂ] W k) : g.baseChange R (f.baseChange R z) = z := by
        have hz := congrArg (fun q : (R ⊗[ℂ] W k) →ₗ[R] (R ⊗[ℂ] W k) => q z) hleft
        simpa using hz
      calc
        x = g.baseChange R (f.baseChange R x) := (hleftx x).symm
        _ = g.baseChange R (f.baseChange R y) := hxy'
        _ = y := hleftx y
    have hincl : Function.Injective inclMap := by
      exact (DirectSum.lmap_injective (fun k => (W k).subtype.baseChange R)).mpr hinj_k
    let e : (⨁ k, R ⊗[ℂ] W k) ≃ₗ[R] LinearMap.range inclMap :=
      LinearEquiv.ofInjective inclMap hincl
    let ψ : (⨁ k, R ⊗[ℂ] W k) →ₗ[R] (⨁ k, R ⊗[ℂ] W k) :=
      e.symm.toLinearMap.comp
        (LinearMap.codRestrict (LinearMap.range inclMap) (φ.comp inclMap) hInvMap)
    have hcomm (x : ⨁ k, R ⊗[ℂ] W k) : incl (ψ x) = φ (incl x) := by
      have hx := e.apply_symm_apply (⟨φ (inclMap x), hInvMap x⟩ : LinearMap.range inclMap)
      have hx' := congrArg (fun y : LinearMap.range inclMap => (y : ⨁ k, R ⊗[ℂ] H k)) hx
      exact hx'
    have hinclLof (k : Fin (K + 1)) (x : R ⊗[ℂ] W k) :
        inclMap (DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] W i) k x) =
          DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) k
            ((W k).subtype.baseChange R x) := by
      change DirectSum.lmap (fun i => (W i).subtype.baseChange R)
        (DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] W i) k x) = _
      rw [DirectSum.lmap_lof]
    have hcoord (j : Fin (K + 1)) (x : ⨁ k, R ⊗[ℂ] W k) :
        DirectSum.component R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) j (inclMap x) =
          (W j).subtype.baseChange R
            (DirectSum.component R (Fin (K + 1)) (fun i => R ⊗[ℂ] W i) j x) := by
      change (incl x) j = (W j).subtype.baseChange R (x j)
      rfl
    have hψ :
        ∀ k j : Fin (K + 1), j ≤ k → ∀ x : R ⊗[ℂ] W k,
        DirectSum.component R (Fin (K + 1)) (fun i => R ⊗[ℂ] W i) j
          ((ψ - u • (LinearMap.id : (⨁ k, R ⊗[ℂ] W k) →ₗ[R] (⨁ k, R ⊗[ℂ] W k)))
            (DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] W i) k x)) = 0 := by
      have hcommSub (x : ⨁ k, R ⊗[ℂ] W k) :
          incl ((ψ - u • (LinearMap.id : (⨁ k, R ⊗[ℂ] W k) →ₗ[R] (⨁ k, R ⊗[ℂ] W k))) x) =
            (φ - u • (LinearMap.id : (⨁ k, R ⊗[ℂ] H k) →ₗ[R] (⨁ k, R ⊗[ℂ] H k))) (incl x) := by
        simp [hcomm x]
      intro k j hkj x
      apply hinj_k j
      rw [← hcoord j ((ψ - u • (LinearMap.id : (⨁ k, R ⊗[ℂ] W k) →ₗ[R] (⨁ k, R ⊗[ℂ] W k)))
        (DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] W i) k x))]
      rw [hcommSub, hinclLof]
      exact hRaise k j hkj ((W k).subtype.baseChange R x)
    have hchar := graded_free_scalar_charpoly
      (b := fun k => (Module.Free.chooseBasis ℂ (W k)).baseChange R)
      (u := u) (φ := ψ) hψ
    have hdim :
        (∑ k : Fin (K + 1), Fintype.card (Module.Free.ChooseBasisIndex ℂ (W k))) =
          Module.finrank ℂ (⨁ k, W k) := by
      rw [Module.finrank_directSum]
      apply Finset.sum_congr rfl
      intro k hk
      exact (Module.finrank_eq_card_basis (Module.Free.chooseBasis ℂ (W k))).symm
    refine ⟨ψ, hcomm, ?_⟩
    rw [hdim] at hchar
    exact hchar
  constructor
  · exact partA.down
  · intro a m ha
    dsimp only
    let p : Polynomial R := Polynomial.X - Polynomial.C u
    have hp_f : p ∣ p ^ a := dvd_pow_self p (by omega)
    have hp_deriv : p ∣ Polynomial.derivative (p ^ a) := by
      rw [Polynomial.derivative_X_sub_C_pow]
      have hexp : a - 1 = (a - 2) + 1 := by omega
      rw [hexp, pow_succ]
      refine ⟨Polynomial.C (a : R) * p ^ (a - 2), ?_⟩
      ring
    have hsecond :
        Polynomial.derivative (Polynomial.derivative (p ^ a)) =
          Polynomial.C (a.descFactorial 2 : R) * p ^ (a - 2) := by
      have h := Polynomial.iterate_derivative_X_sub_pow a 2 u
      simpa [p, Function.iterate_succ_apply, Polynomial.smul_eq_C_mul] using h
    have hp_second : p ∣ Polynomial.derivative (Polynomial.derivative (p ^ a)) := by
      rw [hsecond]
      have hexp : a - 2 = (a - 3) + 1 := by omega
      rw [hexp, pow_succ]
      refine ⟨Polynomial.C (a.descFactorial 2 : R) * p ^ (a - 3), ?_⟩
      ring
    have h0 : p ^ m ∣ (p ^ a) ^ m := pow_dvd_pow_of_dvd hp_f m
    have h1 : p ^ m ∣ (Polynomial.derivative (p ^ a)) ^ m :=
      pow_dvd_pow_of_dvd hp_deriv m
    have h2 : p ^ m ∣ (Polynomial.derivative (Polynomial.derivative (p ^ a))) ^ m :=
      pow_dvd_pow_of_dvd hp_second m
    exact ⟨h0, h1, h2⟩
