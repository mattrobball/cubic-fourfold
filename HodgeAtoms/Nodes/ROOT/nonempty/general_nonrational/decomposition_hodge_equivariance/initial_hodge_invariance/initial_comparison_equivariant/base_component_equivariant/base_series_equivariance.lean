module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.base_raw_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.normalized_coefficients

public noncomputable section

namespace HodgeAtoms

/-- Equivariance of all base coefficients from the column formula and the separate
transformation laws of the ambient and exceptional coordinates. -/
theorem baseSeries_equivariant_of_ringEquiv
    {HX HC : Type*} [Ring HX] [Algebra ℂ HX] [Ring HC] [Algebra ℂ HC]
    (σX : HX ≃ₐ[ℂ] HX) (σ : HC ≃ₐ[ℂ] HC)
    (push : HC →ₗ[ℂ] HX) (hpush : ∀ w, σX (push w) = push (σ w))
    (r : ℕ) (c : Fin (r + 1) → HC) (hc : ∀ i, σ (c i) = c i)
    (τ : ℤ → HX) (hτ : ∀ k : ℕ, σX (τ k) = τ k)
    (s : ℤ)
    {ιX ιZ : Type*} (level : ιZ → Fin (r - 1)) (bX : ιX → HX) (bZ : ιZ → HC)
    (B : (ιX ⊕ ιZ) → ℤ → Polynomial HX)
    (hB :
      let e (ν : ℕ) : Polynomial HC :=
        ∑ i : Fin (r + 1), Polynomial.C (c i) * ((-(ν : ℂ)) • (Polynomial.X : Polynomial HC)) ^ (r - i.val)
      let E : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
        if k = 0 then 1 else
          let product := ((List.range (k - 1)).map fun j => e (j + 1)).prod
          ∑ m ∈ product.support,
            LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • push (product.coeff m)) *
              LaurentPolynomial.T ((m : ℤ) - k)
      let U : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
        LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
      let expQ (u : PowerSeries (LaurentPolynomial HX)) : PowerSeries (LaurentPolynomial HX) :=
        PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
          (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (u ^ i)
      let raw : (ιX ⊕ ιZ) → PowerSeries (LaurentPolynomial HX) :=
        Sum.elim
          (fun i => E * PowerSeries.C (LaurentPolynomial.C (bX i)))
          (fun i => PowerSeries.mk fun k : ℕ =>
            if k = 0 then 0 else
              let insertion : Polynomial HC := ((-1 : ℂ) ^ (level i).val) •
                (Polynomial.C (bZ i) * ((k : ℂ) • (Polynomial.X : Polynomial HC)) ^ ((level i).val + 1))
              let product := ((List.range (k - 1)).map fun j => e (j + 1)).prod * insertion
              ∑ m ∈ product.support,
                LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • push (product.coeff m)) *
                  LaurentPolynomial.T ((m : ℤ) - k))
      ∀ i k, Polynomial.toLaurent (B i k) =
        if 0 ≤ k ∧ s ∣ k then PowerSeries.coeff (k / s).toNat (expQ (-U) * raw i) else 0)
    (v v' : (ιX ⊕ ιZ) →₀ ℂ)
    (hx : σX (v.sum fun i a => Sum.elim (fun iX => a • bX iX) (fun _ => 0) i) =
      v'.sum fun i a => Sum.elim (fun iX => a • bX iX) (fun _ => 0) i)
    (hz : ∀ l : Fin (r - 1),
      σ (v.sum fun i a => Sum.elim (fun _ => 0) (fun iZ => if level iZ = l then a • bZ iZ else 0) i) =
      v'.sum fun i a => Sum.elim (fun _ => 0) (fun iZ => if level iZ = l then a • bZ iZ else 0) i)
    (k : ℤ) (m : ℕ) :
    σX (v.sum fun i a => a • (B i k).coeff m) = v'.sum fun i a => a • (B i k).coeff m := by
  obtain ⟨F, G, hF, hG, hMF, hMG⟩ := baseRawMaps_equivariant push σ σX hpush r c hc
  let raw : ιX ⊕ ιZ → PowerSeries (LaurentPolynomial HX) :=
    Sum.elim (fun i => F (bX i)) (fun i => G (level i).val (bZ i))
  let x (w : ιX ⊕ ιZ →₀ ℂ) := w.sum fun i a =>
    Sum.elim (fun iX => a • bX iX) (fun _ => 0) i
  let z (l : Fin (r - 1)) (w : ιX ⊕ ιZ →₀ ℂ) := w.sum fun i a =>
    Sum.elim (fun _ => 0) (fun iZ => if level iZ = l then a • bZ iZ else 0) i
  have hr (w : ιX ⊕ ιZ →₀ ℂ) :
      (w.sum fun i a => a • raw i) = F (x w) + ∑ l : Fin (r - 1), G l.val (z l w) := by
    simp only [x, z, Finsupp.sum, map_sum]
    rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases i with
    | inl i => simp [raw]
    | inr i => simp [raw, apply_ite, map_smul]
  refine normalizedBaseCoefficients_equivariant σX (fun j => τ j) hτ raw s B ?_ v v' ?_ k m
  · refine fun i j => ?_
    cases i with
    | inl i =>
      change Polynomial.toLaurent (B (.inl i) j) = _
      simp only [raw, Sum.elim_inl, hF]
      exact hB (.inl i) j
    | inr i =>
      simp only [raw, Sum.elim_inr, hG]
      exact hB (.inr i) j
  · have hx' : σX (x v) = x v' := hx
    have hz' (l) : σ (z l v) = z l v' := hz l
    rw [hr, hr, map_add, hMF, hx', map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [hMG, hz']

end HodgeAtoms
