module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Pi

public noncomputable section

open scoped TensorProduct Classical

namespace HodgeAtoms

theorem centerInput_of_blocks {X Z B H K : Type} {n : ℕ}
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Z] [Module ℚ Z]
    [AddCommGroup B] [Module ℚ B] [Ring H] [Algebra ℂ H]
    (dec : (X × (Fin n → Z)) ≃ₗ[ℚ] B)
    (e : (ℂ ⊗[ℚ] Z) ≃ₗ[ℂ] H) (pull : (ℂ ⊗[ℚ] X) →ₗ[ℂ] (ℂ ⊗[ℚ] Z))
    (gB : (ℂ ⊗[ℚ] B) ≃ₗ[ℂ] (ℂ ⊗[ℚ] B)) (σ : H ≃ₐ[ℂ] H)
    (l₀ : Fin n) :
    let ix := (dec.toLinearMap ∘ₗ LinearMap.inl ℚ _ _).baseChange ℂ
    let iz (l : Fin n) := (dec.toLinearMap ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ
      LinearMap.single ℚ _ l).baseChange ℂ
    ∀ (gx : (ℂ ⊗[ℚ] X) ≃ₗ[ℂ] (ℂ ⊗[ℚ] X)) (gz : (ℂ ⊗[ℚ] Z) ≃ₗ[ℂ] (ℂ ⊗[ℚ] Z)),
      gB.toLinearMap.comp ix = ix.comp gx.toLinearMap →
      (∀ l, gB.toLinearMap.comp (iz l) = (iz l).comp gz.toLinearMap) →
      pull.comp gx.toLinearMap = gz.toLinearMap.comp pull →
      (∀ l u, gB (iz l (e.symm u)) = iz l (e.symm (σ u))) →
      Function.Injective (fun u => iz l₀ (e.symm u)) ∧
      ∀ (b : K → ℂ ⊗[ℚ] B) (input : K → LaurentSeries (LaurentPolynomial H)),
        (∀ i, (∃ x, b i = ix x ∧ input i = HahnSeries.C (LaurentPolynomial.C (e (pull x)))) ∨
          ∃ l z, b i = iz l z ∧ input i = HahnSeries.single (-((l.val : ℤ) + 1))
            (LaurentPolynomial.C (((-1 : ℂ) ^ l.val) • e z))) →
        ∀ v v' : K →₀ ℂ, gB (v.sum fun i a => a • b i) = v'.sum (fun i a => a • b i) →
          (v.sum fun i a => a • input i).map (AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom) =
            v'.sum fun i a => a • input i := by
  intro ix iz gx gz hx hz hp hσ
  let px := (LinearMap.fst ℚ X _ ∘ₗ dec.symm.toLinearMap).baseChange ℂ
  let pz (l : Fin n) := (LinearMap.proj l ∘ₗ LinearMap.snd ℚ X _ ∘ₗ
    dec.symm.toLinearMap).baseChange ℂ
  have hxx (x) : px (ix x) = x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, map_add, h, h']
    | tmul c x =>
      change c ⊗ₜ[ℚ] (dec.symm (dec (x, 0))).1 = _
      rw [dec.symm_apply_apply]
  have hzx (l x) : pz l (ix x) = 0 := by
    induction x using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, map_add, h, h', zero_add]
    | tmul c x =>
      change c ⊗ₜ[ℚ] (dec.symm (dec (x, 0))).2 l = 0
      rw [dec.symm_apply_apply]
      exact TensorProduct.tmul_zero _ _
  have hxz (l z) : px (iz l z) = 0 := by
    induction z using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, map_add, h, h', zero_add]
    | tmul c z =>
      change c ⊗ₜ[ℚ] (dec.symm (dec (0, Pi.single l z))).1 = 0
      rw [dec.symm_apply_apply]
      exact TensorProduct.tmul_zero _ _
  have hzz (l j z) : pz j (iz l z) = if j = l then z else 0 := by
    induction z using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, map_add, h, h']; split <;> simp
    | tmul c z =>
      change c ⊗ₜ[ℚ] (dec.symm (dec (0, Pi.single l z))).2 j = _
      rw [dec.symm_apply_apply]
      by_cases hj : j = l
      · subst j; simp
      · simp [hj]
  have hinj : Function.Injective (iz l₀) := by
    intro x y h
    simpa only [hzz, ite_true] using congrArg (pz l₀) h
  refine ⟨hinj.comp e.symm.injective, ?_⟩
  have he (z) : σ (e z) = e (gz z) := by
    have ht := hσ l₀ (e z)
    rw [LinearEquiv.symm_apply_apply] at ht
    have hg : gB (iz l₀ z) = iz l₀ (gz z) := LinearMap.congr_fun (hz l₀) z
    exact (e.symm_apply_eq.mp (hinj (ht.symm.trans hg)))
  intro b input hb v v' hv
  apply HahnSeries.ext
  funext t
  let f : (ℂ ⊗[ℚ] B) →ₗ[ℂ] H :=
    (if t = 0 then (1 : ℂ) else 0) • (e.toLinearMap ∘ₗ pull ∘ₗ px) +
    ∑ l : Fin n, (if t = -((l.val : ℤ) + 1) then (-1 : ℂ) ^ l.val else 0) •
      (e.toLinearMap ∘ₗ pz l)
  have fx (x) : f (ix x) = if t = 0 then e (pull x) else 0 := by
    simp only [f, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, hxx, hzx, map_zero, smul_zero, Finset.sum_const_zero, add_zero,
      LinearEquiv.coe_toLinearMap]
    split <;> simp
  have fz (l z) : f (iz l z) =
      if t = -((l.val : ℤ) + 1) then ((-1 : ℂ) ^ l.val) • e z else 0 := by
    simp only [f, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, hxz, map_zero, smul_zero, zero_add, LinearEquiv.coe_toLinearMap]
    rw [Finset.sum_eq_single l]
    · rw [hzz, ite_eq_left rfl]
      split <;> simp
    · intro j _ hj
      rw [hzz, ite_eq_right hj, map_zero, smul_zero]
    · simp
  have hbi (i) : (input i).coeff t = LaurentPolynomial.C (f (b i)) ∧
      σ (f (b i)) = f (gB (b i)) := by
    rcases hb i with ⟨x, h, hi⟩ | ⟨l, z, h, hi⟩
    · have hg : gB (ix x) = ix (gx x) := LinearMap.congr_fun hx x
      have hg' : pull (gx x) = gz (pull x) := LinearMap.congr_fun hp x
      rw [h, hi, HahnSeries.C_apply, HahnSeries.coeff_single, hg, fx, fx, hg']
      split <;> simp [he]
    · have hg : gB (iz l z) = iz l (gz z) := LinearMap.congr_fun (hz l) z
      rw [h, hi, HahnSeries.coeff_single, hg, fz, fz]
      split <;> simp [he]
  let ct : LaurentSeries (LaurentPolynomial H) →ₗ[ℂ] LaurentPolynomial H :=
    { toFun := fun x => x.coeff t
      map_add' := fun _ _ => HahnSeries.coeff_add
      map_smul' := fun _ _ => HahnSeries.coeff_smul }
  let cc : H →ₗ[ℂ] LaurentPolynomial H :=
    { toFun := LaurentPolynomial.C
      map_add' := map_add _
      map_smul' := by
        intro a x
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
        rfl }
  have hw (w : K →₀ ℂ) : (w.sum fun i a => a • input i).coeff t =
      LaurentPolynomial.C (f (w.sum fun i a => a • b i)) := by
    change ct _ = cc (f _)
    simp only [Finsupp.sum, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun x => w i • x) (hbi i).1
  change AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom
    ((v.sum fun i a => a • input i).coeff t) = _
  rw [hw, hw, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single,
    LaurentPolynomial.single_eq_C, ← hv]
  refine congrArg LaurentPolynomial.C ?_
  change σ (f _) = _
  simp only [Finsupp.sum, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun x => v i • x) (hbi i).2

end HodgeAtoms
