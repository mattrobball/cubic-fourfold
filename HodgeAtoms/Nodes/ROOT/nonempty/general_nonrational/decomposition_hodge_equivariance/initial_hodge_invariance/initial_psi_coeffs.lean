module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Order.WellFoundedSet
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open AlgebraicGeometry CategoryTheory

public noncomputable section

namespace HodgeAtoms

/-- One entry of the coefficient matrix of the initial columns `B` and `C`
over `LaurentSeries (Polynomial ℂ)`, built coefficientwise from `B` and `C`
using the support bounds. -/
noncomputable def initialPsiEntry
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {ιX ιZ : ℕ → Type}
    (bX : ∀ d, Module.Basis (ιX d) ℂ ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (bZ : ∀ d, Module.Basis (ιZ d) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (B : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (C : Fin (r - 1) → ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
      Polynomial (OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hBsupp : ∀ i k, B i k ≠ 0 →
      0 ≤ k ∧ (if Even r then (1 : ℤ) else 2) * ((r : ℤ) - 1) ∣ k)
    (hCsuppInl : ∀ (j : Fin (r - 1)) (i : Σ d, ιX d) (k : ℤ),
      C j (Sum.inl i) k ≠ 0 → centerAmplitudePower r hr ≤ k)
    (hCsuppInr : ∀ (j : Fin (r - 1)) (i : Σ d, Fin (r - 1) × ιZ d) (k : ℤ),
      C j (Sum.inr i) k ≠ 0 →
      centerAmplitudePower r hr -
        (if Even r then (1 : ℤ) else 2) * ((i.2.1.val + 1 : ℕ) : ℤ) ≤ k)
    (hIci : ∀ b : ℤ, (Set.Ici b).IsPWO)
    (i : (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d))
    (j : (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)) :
    LaurentSeries (Polynomial ℂ) :=
  Sum.elim
    (fun (i' : Σ d, ιX d) => HahnSeries.mk (Γ := ℤ) (R := Polynomial ℂ)
      (fun (k : ℤ) => ∑ m ∈ (B j k).support,
        Polynomial.C ((bX i'.1).repr (((B j k).coeff m) i'.1) i'.2) *
          Polynomial.X ^ m) (by
      apply (hIci 0).mono
      intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      simp only [Set.mem_Ici]
      exact (hBsupp j k (fun hBk => hk (by simp [hBk]))).1))
    (fun (i' : Σ d, Fin (r - 1) × ιZ d) => HahnSeries.mk (Γ := ℤ) (R := Polynomial ℂ)
      (fun (k : ℤ) => ∑ m ∈ (C i'.2.1 j k).support,
        Polynomial.C ((bZ i'.1).repr ((ordinaryCohomologyPullback ℂ
          (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv)
          ((C i'.2.1 j k).coeff m)) i'.1) i'.2.2) *
          Polynomial.X ^ m) (by
      apply ((hIci (centerAmplitudePower r hr -
        (if Even r then (1 : ℤ) else 2) *
          ↑(Sum.elim (fun _ : Σ d, ιX d => (0 : ℕ))
            (fun (x : Σ d, Fin (r - 1) × ιZ d) => (x.2.1.val + 1 : ℕ)) j)))).mono
      intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      simp only [Set.mem_Ici]
      have hne : C i'.2.1 j k ≠ 0 := fun hCk => hk (by simp [hCk])
      cases j with
      | inl x =>
        simp only [Sum.elim_inl, Nat.cast_zero, mul_zero, sub_zero]
        exact hCsuppInl i'.2.1 x k hne
      | inr x =>
        simp only [Sum.elim_inr]
        exact hCsuppInr i'.2.1 x k hne)) i

/-- The coefficient matrix of the initial columns `B` and `C` over
`LaurentSeries (Polynomial ℂ)`: existence and formulas, from the support
bounds on `B` and `C`. -/
theorem initialPsiCoeffs
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {ιX ιZ : ℕ → Type}
    (bX : ∀ d, Module.Basis (ιX d) ℂ ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (bZ : ∀ d, Module.Basis (ιZ d) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (B : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (C : Fin (r - 1) → ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
      Polynomial (OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hBsupp : ∀ i k, B i k ≠ 0 →
      0 ≤ k ∧ (if Even r then (1 : ℤ) else 2) * ((r : ℤ) - 1) ∣ k)
    (hCsuppInl : ∀ (j : Fin (r - 1)) (i : Σ d, ιX d) (k : ℤ),
      C j (Sum.inl i) k ≠ 0 → centerAmplitudePower r hr ≤ k)
    (hCsuppInr : ∀ (j : Fin (r - 1)) (i : Σ d, Fin (r - 1) × ιZ d) (k : ℤ),
      C j (Sum.inr i) k ≠ 0 →
      centerAmplitudePower r hr -
        (if Even r then (1 : ℤ) else 2) * ((i.2.1.val + 1 : ℕ) : ℤ) ≤ k) :
    ∃ Ψ : Matrix ((Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d))
        ((Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)) (LaurentSeries (Polynomial ℂ)),
      (∀ (i : Σ d, ιX d) (j : (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)) (k : ℤ) (m : ℕ),
        ((Ψ (.inl i) j).coeff k).coeff m =
          (bX i.1).repr (((B j k).coeff m) i.1) i.2) ∧
      ∀ (i : Σ d, ιZ d) (l : Fin (r - 1))
        (j : (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)) (k : ℤ) (m : ℕ),
        ((Ψ (.inr ⟨i.1, l, i.2⟩) j).coeff k).coeff m =
          (bZ i.1).repr ((ordinaryCohomologyPullback ℂ
            (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv)
            ((C l j k).coeff m)) i.1) i.2 := by
  have hIci : ∀ b : ℤ, (Set.Ici b).IsPWO := by
    intro b
    have h := Set.IsPWO.image_of_monotone (s := (Set.univ : Set ℕ))
      (Set.isPWO_of_wellQuasiOrderedLE _)
      (f := fun n : ℕ => b + (n : ℤ))
      (fun a c hac => by
        have h2 : (a : ℤ) ≤ (c : ℤ) := by exact_mod_cast hac
        show b + (a : ℤ) ≤ b + (c : ℤ)
        omega)
    have himg : (fun n : ℕ => b + (n : ℤ)) '' Set.univ = Set.Ici b := by
      ext k
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ici]
      constructor
      · rintro ⟨n, rfl⟩
        omega
      · intro hk
        refine ⟨(k - b).toNat, ?_⟩
        have h1 : (((k - b).toNat : ℕ) : ℤ) = k - b :=
          Int.toNat_of_nonneg (by omega)
        omega
    rwa [himg] at h
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℂ) (m : ℕ),
      (∑ m' ∈ s, f m').coeff m = ∑ m' ∈ s, (f m').coeff m := by
    intro s f m
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
  refine ⟨Matrix.of (initialPsiEntry X I r hr codimension bX bZ B C hBsupp hCsuppInl
    hCsuppInr hIci), ?_, ?_⟩
  · intro i j k m
    show ((∑ m' ∈ (B j k).support,
      Polynomial.C ((bX i.1).repr (((B j k).coeff m') i.1) i.2) *
        Polynomial.X ^ m').coeff m) =
      (bX i.1).repr (((B j k).coeff m) i.1) i.2
    rw [hsum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · have h0 : (B j k).coeff m = 0 := Polynomial.notMem_support_iff.mp hm
      simp [h0]
  · intro i l j k m
    show ((∑ m' ∈ (C l j k).support,
      Polynomial.C ((bZ i.1).repr ((ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv)
        ((C l j k).coeff m')) i.1) i.2) *
        Polynomial.X ^ m').coeff m) =
      (bZ i.1).repr ((ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv)
        ((C l j k).coeff m)) i.1) i.2
    rw [hsum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · have h0 : (C l j k).coeff m = 0 := Polynomial.notMem_support_iff.mp hm
      simp [h0]

end HodgeAtoms
