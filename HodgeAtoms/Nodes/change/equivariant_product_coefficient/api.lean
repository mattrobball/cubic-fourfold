module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients.api

public noncomputable section

open scoped Classical

namespace HodgeAtoms.EquivariantConnection

local notation "Borel" => BorelCohomologyRing

/-- Unfolding of the product coefficient into the graded product coefficient. -/
theorem productCoefficient_eq
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {D J : Type} [LinearOrder J]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (Borel F ℂ)]
    (pairing : Borel F ℂ ≃ₗ[A] Module.Dual A (Borel F ℂ))
    (bulkDeg : J → ℕ)
    (bulk : ∀ j, (borelCohomology (ModuleCat.of ℂ ℂ) F (bulkDeg j) : Type))
    (correlator : D → ℕ → List (Borel F ℂ) → Module.Dual A (Borel F ℂ))
    (aDeg : ℕ) (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (c : Borel F ℂ) (d : D) (m : J →₀ ℕ) :
    productCoefficient pairing bulkDeg bulk correlator aDeg a c d m =
      gradedProductCoefficient pairing (fun j => decide (Odd (bulkDeg j)))
        (fun j => DirectSum.of (fun t : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j) (bulk j))
        correlator (decide (Odd aDeg))
        (DirectSum.of (fun t : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) c d m := by
  rfl

/-- Additivity of the product coefficient in its first homogeneous input. -/
theorem productCoefficient_add_left
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {D J : Type} [LinearOrder J]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (Borel F ℂ)]
    (pairing : Borel F ℂ ≃ₗ[A] Module.Dual A (Borel F ℂ))
    (bulkDeg : J → ℕ)
    (bulk : ∀ j, (borelCohomology (ModuleCat.of ℂ ℂ) F (bulkDeg j) : Type))
    (correlator : D → ℕ → List (Borel F ℂ) → Module.Dual A (Borel F ℂ))
    (aDeg : ℕ)
    (a₁ a₂ : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (c : Borel F ℂ) (d : D) (m : J →₀ ℕ)
    (hcorr : ∀ (d : D) (n : ℕ) (x y : Borel F ℂ) (rest : List (Borel F ℂ)),
      correlator d n ((x + y) :: rest) =
        correlator d n (x :: rest) + correlator d n (y :: rest)) :
    productCoefficient pairing bulkDeg bulk correlator aDeg (a₁ + a₂) c d m =
      productCoefficient pairing bulkDeg bulk correlator aDeg a₁ c d m +
        productCoefficient pairing bulkDeg bulk correlator aDeg a₂ c d m := by
  classical
  let β : ℕ → Type := fun t => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)
  let bulk' : J → Borel F ℂ := fun j => DirectSum.of β (bulkDeg j) (bulk j)
  let oddB : J → Bool := fun j => decide (Odd (bulkDeg j))
  let X12 : Borel F ℂ := DirectSum.of β aDeg (a₁ + a₂)
  let X1 : Borel F ℂ := DirectSum.of β aDeg a₁
  let X2 : Borel F ℂ := DirectSum.of β aDeg a₂
  have hof : X12 = X1 + X2 := by
    change DirectSum.of β aDeg (a₁ + a₂) =
      DirectSum.of β aDeg a₁ + DirectSum.of β aDeg a₂
    ext j
    rw [DirectSum.add_apply]
    by_cases hj : j = aDeg
    · subst hj
      simp [DirectSum.of_eq_same]
    · simp [DirectSum.of_eq_of_ne (β := β) aDeg j (a₁ + a₂) hj,
        DirectSum.of_eq_of_ne (β := β) aDeg j a₁ hj,
        DirectSum.of_eq_of_ne (β := β) aDeg j a₂ hj]
  have hterm : ∀ k : ℕ,
      descendantBulkCoefficient oddB m (fun word : List J =>
        correlator d 0 (X12 :: DirectSum.of β k (c k) :: word.map bulk')) =
      descendantBulkCoefficient oddB m (fun word : List J =>
        correlator d 0 (X1 :: DirectSum.of β k (c k) :: word.map bulk')) +
      descendantBulkCoefficient oddB m (fun word : List J =>
        correlator d 0 (X2 :: DirectSum.of β k (c k) :: word.map bulk')) := by
    intro k
    have hfun : (fun word : List J =>
        correlator d 0 (X12 :: DirectSum.of β k (c k) :: word.map bulk')) =
        (fun word : List J =>
          correlator d 0 (X1 :: DirectSum.of β k (c k) :: word.map bulk') +
          correlator d 0 (X2 :: DirectSum.of β k (c k) :: word.map bulk')) := by
      funext word
      rw [show X12 = X1 + X2 from hof]
      exact hcorr d 0 X1 X2 _
    rw [hfun, descendantBulkCoefficient_add]
  rw [productCoefficient_eq, gradedProductCoefficient_eq, productCoefficient_eq,
    gradedProductCoefficient_eq, productCoefficient_eq, gradedProductCoefficient_eq]
  have hsum : (∑ k ∈ c.support,
      ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity oddB) m) then 1 else 0)) •
        descendantBulkCoefficient oddB m (fun word : List J =>
          correlator d 0 (X12 :: DirectSum.of β k (c k) :: word.map bulk'))) =
      (∑ k ∈ c.support,
        ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity oddB) m) then 1 else 0)) •
          descendantBulkCoefficient oddB m (fun word : List J =>
            correlator d 0 (X1 :: DirectSum.of β k (c k) :: word.map bulk'))) +
      (∑ k ∈ c.support,
        ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity oddB) m) then 1 else 0)) •
          descendantBulkCoefficient oddB m (fun word : List J =>
            correlator d 0 (X2 :: DirectSum.of β k (c k) :: word.map bulk'))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hterm k, smul_add]
  rw [hsum, map_add, smul_add]

/-- Vanishing of the product coefficient when the first homogeneous input is zero. -/
theorem productCoefficient_zero_left
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {D J : Type} [LinearOrder J]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (Borel F ℂ)]
    (pairing : Borel F ℂ ≃ₗ[A] Module.Dual A (Borel F ℂ))
    (bulkDeg : J → ℕ)
    (bulk : ∀ j, (borelCohomology (ModuleCat.of ℂ ℂ) F (bulkDeg j) : Type))
    (correlator : D → ℕ → List (Borel F ℂ) → Module.Dual A (Borel F ℂ))
    (aDeg : ℕ) (c : Borel F ℂ) (d : D) (m : J →₀ ℕ)
    (hcorr : ∀ (d : D) (n : ℕ) (x y : Borel F ℂ) (rest : List (Borel F ℂ)),
      correlator d n ((x + y) :: rest) =
        correlator d n (x :: rest) + correlator d n (y :: rest)) :
    productCoefficient pairing bulkDeg bulk correlator aDeg
      (0 : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type)) c d m = 0 := by
  have h := productCoefficient_add_left pairing bulkDeg bulk correlator aDeg
    (0 : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (0 : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type)) c d m hcorr
  have h' := congrArg
    (fun z => z - productCoefficient pairing bulkDeg bulk correlator aDeg
      (0 : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type)) c d m) h
  simpa using h'.symm

/-- Homogeneity of the product coefficient in its first homogeneous input for scalar
multiplication by a complex number. -/
theorem productCoefficient_smul_left
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {D J : Type} [LinearOrder J]
    [Module (Polynomial ℂ) (Borel F ℂ)]
    (pairing : Borel F ℂ ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) (Borel F ℂ))
    (bulkDeg : J → ℕ)
    (bulk : ∀ j, (borelCohomology (ModuleCat.of ℂ ℂ) F (bulkDeg j) : Type))
    (correlator : D → ℕ → List (Borel F ℂ) →
      Module.Dual (Polynomial ℂ) (Borel F ℂ))
    (aDeg : ℕ) (r : ℂ) (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (c : Borel F ℂ) (d : D) (m : J →₀ ℕ)
    (hcorr_smul : ∀ (d : D) (n : ℕ) (p : Polynomial ℂ) (x : Borel F ℂ)
      (rest : List (Borel F ℂ)),
      correlator d n ((p • x) :: rest) = p • correlator d n (x :: rest))
    (hconst : ∀ (r : ℂ) (x : Borel F ℂ), (Polynomial.C r) • x = r • x) :
    productCoefficient pairing bulkDeg bulk correlator aDeg (r • a) c d m =
      r • productCoefficient pairing bulkDeg bulk correlator aDeg a c d m := by
  classical
  let β : ℕ → Type := fun t => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)
  let bulk' : J → Borel F ℂ := fun j => DirectSum.of β (bulkDeg j) (bulk j)
  let oddB : J → Bool := fun j => decide (Odd (bulkDeg j))
  let Xa : Borel F ℂ := DirectSum.of β aDeg a
  let Xr : Borel F ℂ := DirectSum.of β aDeg (r • a)
  have hXr : Xr = (Polynomial.C r) • Xa := by
    change DirectSum.of β aDeg (r • a) = (Polynomial.C r) • DirectSum.of β aDeg a
    rw [hconst r (DirectSum.of β aDeg a)]
    ext j
    rw [DirectSum.smul_apply]
    by_cases hj : j = aDeg
    · subst hj
      simp [DirectSum.of_eq_same]
    · simp [DirectSum.of_eq_of_ne (β := β) aDeg j (r • a) hj,
        DirectSum.of_eq_of_ne (β := β) aDeg j a hj]
  have hterm : ∀ k : ℕ,
      descendantBulkCoefficient oddB m (fun word : List J =>
        correlator d 0 (Xr :: DirectSum.of β k (c k) :: word.map bulk')) =
      (Polynomial.C r) • descendantBulkCoefficient oddB m (fun word : List J =>
        correlator d 0 (Xa :: DirectSum.of β k (c k) :: word.map bulk')) := by
    intro k
    have hfun : (fun word : List J =>
        correlator d 0 (Xr :: DirectSum.of β k (c k) :: word.map bulk')) =
        (fun word : List J => (Polynomial.C r) •
          correlator d 0 (Xa :: DirectSum.of β k (c k) :: word.map bulk')) := by
      funext word
      rw [show Xr = (Polynomial.C r) • Xa from hXr]
      exact hcorr_smul d 0 (Polynomial.C r) Xa _
    rw [hfun]
    have hmap := descendantBulkCoefficient_map
      (((Polynomial.C r) • (LinearMap.id :
        Module.Dual (Polynomial ℂ) (Borel F ℂ) →ₗ[Polynomial ℂ]
        Module.Dual (Polynomial ℂ) (Borel F ℂ))).restrictScalars ℚ)
      oddB m (fun word => correlator d 0
        (Xa :: DirectSum.of β k (c k) :: word.map bulk'))
    simpa [LinearMap.restrictScalars_apply] using hmap.symm
  have hV : (∑ k ∈ c.support,
      ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity oddB) m) then 1 else 0)) •
        descendantBulkCoefficient oddB m (fun word : List J =>
          correlator d 0 (Xr :: DirectSum.of β k (c k) :: word.map bulk'))) =
      (Polynomial.C r) • (∑ k ∈ c.support,
        ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity oddB) m) then 1 else 0)) •
          descendantBulkCoefficient oddB m (fun word : List J =>
            correlator d 0 (Xa :: DirectSum.of β k (c k) :: word.map bulk'))) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hterm k, smul_comm]
  rw [productCoefficient_eq, gradedProductCoefficient_eq, productCoefficient_eq,
    gradedProductCoefficient_eq]
  rw [hV, map_smul, hconst r (pairing.symm _)]
  simp only [oddB, bulk', Xa, β]
  have hs : ((-1 : ℤ) ^ (if decide (Odd aDeg) then
      TauCeti.oddDegree (parity (fun j => decide (Odd (bulkDeg j)))) m else 0)) = 1 ∨
      ((-1 : ℤ) ^ (if decide (Odd aDeg) then
        TauCeti.oddDegree (parity (fun j => decide (Odd (bulkDeg j)))) m else 0)) = -1 :=
    neg_one_pow_eq_or (R := ℤ) _
  rcases hs with h | h <;> rw [h] <;> simp

/-- Additivity of the product coefficient in its second input, for a correlator additive in
every insertion slot after a fixed prefix. -/
theorem productCoefficient_add_right
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {D J : Type} [LinearOrder J]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (Borel F ℂ)]
    (pairing : Borel F ℂ ≃ₗ[A] Module.Dual A (Borel F ℂ))
    (bulkDeg : J → ℕ)
    (bulk : ∀ j, (borelCohomology (ModuleCat.of ℂ ℂ) F (bulkDeg j) : Type))
    (correlator : D → ℕ → List (Borel F ℂ) → Module.Dual A (Borel F ℂ))
    (aDeg : ℕ) (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (c₁ c₂ : Borel F ℂ) (d : D) (m : J →₀ ℕ)
    (hcorr : ∀ (d : D) (n : ℕ) (pre : List (Borel F ℂ))
      (x y : Borel F ℂ) (rest : List (Borel F ℂ)),
      correlator d n (pre ++ (x + y) :: rest) =
        correlator d n (pre ++ x :: rest) + correlator d n (pre ++ y :: rest)) :
    productCoefficient pairing bulkDeg bulk correlator aDeg a (c₁ + c₂) d m =
      productCoefficient pairing bulkDeg bulk correlator aDeg a c₁ d m +
        productCoefficient pairing bulkDeg bulk correlator aDeg a c₂ d m := by
  classical
  let β : ℕ → Type := fun t => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)
  let bulk' : J → DirectSum ℕ β := fun j => DirectSum.of β (bulkDeg j) (bulk j)
  let a' : DirectSum ℕ β := DirectSum.of β aDeg a
  have hcorr' : ∀ (d : D) (n : ℕ) (x y : DirectSum ℕ β) (rest : List (DirectSum ℕ β)),
      correlator d n (a' :: (x + y) :: rest) =
        correlator d n (a' :: x :: rest) + correlator d n (a' :: y :: rest) := by
    intro d n x y rest
    simpa using hcorr d n [a'] x y rest
  rw [productCoefficient_eq, productCoefficient_eq, productCoefficient_eq]
  exact gradedProductCoefficient_add pairing (fun j => decide (Odd (bulkDeg j))) bulk'
    correlator (decide (Odd aDeg)) a' hcorr' c₁ c₂ d m

/-- Vanishing of the product coefficient when the second input is zero. -/
theorem productCoefficient_zero_right
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {D J : Type} [LinearOrder J]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (Borel F ℂ)]
    (pairing : Borel F ℂ ≃ₗ[A] Module.Dual A (Borel F ℂ))
    (bulkDeg : J → ℕ)
    (bulk : ∀ j, (borelCohomology (ModuleCat.of ℂ ℂ) F (bulkDeg j) : Type))
    (correlator : D → ℕ → List (Borel F ℂ) → Module.Dual A (Borel F ℂ))
    (aDeg : ℕ) (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (d : D) (m : J →₀ ℕ) :
    productCoefficient pairing bulkDeg bulk correlator aDeg a (0 : Borel F ℂ) d m = 0 := by
  rw [productCoefficient_eq]
  exact gradedProductCoefficient_zero pairing _ _ correlator _ _ d m

/-- Homogeneity of the product coefficient in its second input for scalar multiplication by
a complex number. -/
theorem productCoefficient_smul_right
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {D J : Type} [LinearOrder J]
    [Module (Polynomial ℂ) (Borel F ℂ)]
    (pairing : Borel F ℂ ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) (Borel F ℂ))
    (bulkDeg : J → ℕ)
    (bulk : ∀ j, (borelCohomology (ModuleCat.of ℂ ℂ) F (bulkDeg j) : Type))
    (correlator : D → ℕ → List (Borel F ℂ) →
      Module.Dual (Polynomial ℂ) (Borel F ℂ))
    (aDeg : ℕ) (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (r : ℂ) (c : Borel F ℂ) (d : D) (m : J →₀ ℕ)
    (hcorr_add : ∀ (d : D) (n : ℕ) (pre : List (Borel F ℂ))
      (x y : Borel F ℂ) (rest : List (Borel F ℂ)),
      correlator d n (pre ++ (x + y) :: rest) =
        correlator d n (pre ++ x :: rest) + correlator d n (pre ++ y :: rest))
    (hcorr_smul : ∀ (d : D) (n : ℕ) (pre : List (Borel F ℂ)) (p : Polynomial ℂ)
      (x : Borel F ℂ) (rest : List (Borel F ℂ)),
      correlator d n (pre ++ (p • x) :: rest) =
        p • correlator d n (pre ++ x :: rest))
    (hpar : ∀ (k : ℕ) (x : (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (j : ℕ),
      ((Polynomial.C r) • DirectSum.of (fun t : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) k x) j ≠ 0 →
        (Odd j ↔ Odd k))
    (hconst : ∀ (r : ℂ) (x : Borel F ℂ), (Polynomial.C r) • x = r • x) :
    productCoefficient pairing bulkDeg bulk correlator aDeg a (r • c) d m =
      r • productCoefficient pairing bulkDeg bulk correlator aDeg a c d m := by
  classical
  let β : ℕ → Type := fun t => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)
  let bulk' : J → DirectSum ℕ β := fun j => DirectSum.of β (bulkDeg j) (bulk j)
  let a' : DirectSum ℕ β := DirectSum.of β aDeg a
  have hcorr_add' : ∀ (d : D) (n : ℕ) (x y : DirectSum ℕ β) (rest : List (DirectSum ℕ β)),
      correlator d n (a' :: (x + y) :: rest) =
        correlator d n (a' :: x :: rest) + correlator d n (a' :: y :: rest) := by
    intro d n x y rest
    simpa using hcorr_add d n [a'] x y rest
  have hcorr_smul' : ∀ (d : D) (n : ℕ) (x : DirectSum ℕ β) (rest : List (DirectSum ℕ β)),
      correlator d n (a' :: (Polynomial.C r • x) :: rest) =
        Polynomial.C r • correlator d n (a' :: x :: rest) := by
    intro d n x rest
    simpa using hcorr_smul d n [a'] (Polynomial.C r) x rest
  have hcorr0' : ∀ (d : D) (n : ℕ) (rest : List (DirectSum ℕ β)),
      correlator d n (a' :: (0 : DirectSum ℕ β) :: rest) = 0 := by
    intro d n rest
    have h := hcorr_add' d n 0 0 rest
    have h2 := congrArg (fun z => z - correlator d n (a' :: (0 : DirectSum ℕ β) :: rest)) h
    simpa using h2.symm
  have h' := gradedProductCoefficient_smul pairing (fun j => decide (Odd (bulkDeg j)))
    bulk' correlator (decide (Odd aDeg)) a' (Polynomial.C r)
    hcorr_add' hcorr_smul' hcorr0' hpar c d m
  rw [productCoefficient_eq, productCoefficient_eq]
  -- compare both sides using hconst
  have hc : r • c = (Polynomial.C r) • c := (hconst r c).symm
  have hr : r • gradedProductCoefficient pairing (fun j => decide (Odd (bulkDeg j)))
      bulk' correlator (decide (Odd aDeg)) a' c d m =
      (Polynomial.C r) • gradedProductCoefficient pairing (fun j => decide (Odd (bulkDeg j)))
        bulk' correlator (decide (Odd aDeg)) a' c d m :=
    (hconst r (gradedProductCoefficient pairing (fun j => decide (Odd (bulkDeg j)))
      bulk' correlator (decide (Odd aDeg)) a' c d m)).symm
  rw [hc, h', hr]

end HodgeAtoms.EquivariantConnection
