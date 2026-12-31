module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.product
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.singleton
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.geometric_flow
import TauCeti.RingTheory.PowerSeries.ChernCharacter
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The equivariant Euler class written as rank factors times the exponential of Chern characters is
the product over the weights of the polynomials in the Chern classes. -/
theorem laurentTensorCoeff_equivariantEulerClass
    (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (p : ℤ) :
    TauCeti.laurentTensorCoeff ℂ (CohomologyRing F) (equivariantEulerClass F hW V) p =
      (gradedBundleEquivariantEulerClass F W V).coeff p := by
  classical
  let H := QRR.CohomologyRing F
  let D := TopologicalSpace.dim F.over.left
  let l : List W := (Finset.univ : Finset W).sort (· ≤ ·)
  let r : W → ℕ := fun α => (V α).rank (genericPoint F.scheme)
  let E : ∀ α : W, FiniteLocallyFreeSheaf.FixedRank F.over.left (r α) :=
    fun α => ⟨V α, isConstantRank_rank_genericPoint (V α)⟩
  let c : ∀ α : W, ℕ → H := fun α i =>
    DirectSum.of (cohomologyPart F) (2 * i)
      ((algebraicBundleSingularChernCharacter F.over (r α) (E α) ℂ).1 i)
  let qfactor : W → Polynomial H := fun α =>
    ∑ i ∈ Finset.range (r α + 1),
      Polynomial.C ((((α : ℤ) : ℂ) ^ (r α - i)) • c α i) *
        Polynomial.X ^ (r α - i)
  let Q : Polynomial H := (l.map qfactor).prod
  let A := LaurentPolynomial ℂ ⊗[ℂ] H
  let iR : H →+* A :=
    (Algebra.TensorProduct.includeRight (R := ℂ)
      (A := LaurentPolynomial ℂ) (B := H)).toRingHom
  let xLaurent : A := LaurentPolynomial.T (-1 : ℤ) ⊗ₜ[ℂ] (1 : H)
  have hiR_apply (x : H) : iR x = (1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] x := by
    change Algebra.TensorProduct.includeRight (R := ℂ)
      (A := LaurentPolynomial ℂ) (B := H) x = _
    exact Algebra.TensorProduct.includeRight_apply x
  have hiR_commute : ∀ a : H, Commute (iR a) xLaurent := by
    intro a
    dsimp only [xLaurent]
    change (iR a) * (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] (1 : H)) =
      (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] (1 : H)) * (iR a)
    rw [hiR_apply a, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    simp
  let Φ : Polynomial H →+* A :=
    Polynomial.eval₂RingHom' iR xLaurent hiR_commute
  have hbundleRank : ∀ α : W, QRR.bundleRank F (V α) = r α := by
    intro α
    rw [QRR.bundleRank_def]
    exact ((FiniteLocallyFreeSheaf.isConstantRank_iff (V α) _).mp
      (QRR.exists_isConstantRank F (V α)).choose_spec (genericPoint F.scheme)).symm
  have hα_ne : ∀ α : W, (α : ℤ) ≠ 0 := fun α h => hW (h ▸ α.2)
  have hWα : ∀ α : W, (0 : ℤ) ∉ ({(α : ℤ)} : Finset ℤ) := by
    intro α
    simpa using (show (0 : ℤ) ≠ (α : ℤ) from fun h => hW (h.symm ▸ α.2))
  have hc_zero_dim : ∀ (α : W) (j : ℕ), D < j → c α j = 0 := by
    intro α j hj
    have h2 : 2 * D < 2 * j := by omega
    exact cohomology_eq_zero F (2 * j) (by simpa [D] using h2) _
      (DirectSum.of_mem_summand (2 * j) _)
  have hc_zero_rank : ∀ (α : W) (j : ℕ), r α < j → c α j = 0 := by
    intro α j hj
    obtain ⟨f, hf, -⟩ := QRR.bundle_chern_evaluation F (V α)
    have h := hf j
    rw [show c α j = f (PowerSeries.coeff j
        (TauCeti.chernSeries (MvPolynomial.X : Fin (r α) → MvPolynomial (Fin (r α)) ℂ)))
        from h]
    rw [TauCeti.coeff_chernSeries_of_lt _ hj]
    exact map_zero f
  have htwist_coeff_zero : ∀ j : ℕ, D < j →
      (twistCohomologyClass F hW V (-1)).coeff j = 0 := by
    intro j hj
    rw [twistCohomologyClass_neg_coeff (F := F) (W := W) hW V j]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [twistExponent_pow_coeff_eq_zero (F := F) (W := W) V r j hj, smul_zero]
  have hdeg_twist : (twistCohomologyClass F hW V (-1)).natDegree ≤ D :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => htwist_coeff_zero N hN
  have hto (h : H) (n : ℕ) :
      TauCeti.toLaurentTensor ℂ H (Polynomial.C h * Polynomial.X ^ n) =
        LaurentPolynomial.T (n : ℤ) ⊗ₜ[ℂ] h := by
    rw [map_mul, TauCeti.toLaurentTensor_C, map_pow, TauCeti.toLaurentTensor_X,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]
    simp [LaurentPolynomial.T_pow]
  have hΦ_eval (q : Polynomial H) (hq : q.natDegree ≤ D) :
      Φ q = ∑ j ∈ Finset.range (D + 1),
        LaurentPolynomial.T (-(j : ℤ)) ⊗ₜ[ℂ] q.coeff j := by
    have hlt : q.natDegree < D + 1 := Nat.lt_succ_of_le hq
    change Polynomial.eval₂ iR xLaurent q = _
    rw [Polynomial.eval₂_eq_sum_range' (p := q) iR hlt xLaurent]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hxpow : xLaurent ^ j =
        LaurentPolynomial.T (-(j : ℤ)) ⊗ₜ[ℂ] (1 : H) := by
      dsimp only [xLaurent]
      rw [Algebra.TensorProduct.tmul_pow, LaurentPolynomial.T_pow]
      simp
    rw [hxpow, hiR_apply, Algebra.TensorProduct.tmul_mul_tmul]
    simp
  have hInv : invTwistCohomologyClass F hW V =
      Φ (twistCohomologyClass F hW V (-1)) := by
    rw [invTwistCohomologyClass_def (F := F) (V := V) hW, hΦ_eval _ hdeg_twist]
  have hΦ_prod :
      Φ (twistCohomologyClass F hW V (-1)) =
        (l.map fun α : W =>
          Φ (twistCohomologyClass F (W := {(α : ℤ)}) (hWα α)
            (fun _ => V α) (-1))).prod := by
    rw [twistCohomologyClass_neg_product (F := F) (W := W) hW V, map_list_prod]
    dsimp only [l]
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro α _
    rfl
  have hsingleCoeff (α : W) (j : ℕ) :
      (twistCohomologyClass F (W := {(α : ℤ)}) (hWα α)
        (fun _ => V α) (-1)).coeff j = ((α : ℂ)⁻¹) ^ j • c α j := by
    rw [twistCohomologyClass_singleton_coeff F (α : ℤ) (hα_ne α) (V α) j]
  have hsingle_coeff_zero (α : W) (j : ℕ) (hj : D < j) :
      (twistCohomologyClass F (W := {(α : ℤ)}) (hWα α)
        (fun _ => V α) (-1)).coeff j = 0 := by
    rw [hsingleCoeff α j, hc_zero_dim α j hj, smul_zero]
  have hsingle_deg (α : W) :
      (twistCohomologyClass F (W := {(α : ℤ)}) (hWα α)
        (fun _ => V α) (-1)).natDegree ≤ D :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
      hsingle_coeff_zero α N hN
  have hΦ_single (α : W) :
      Φ (twistCohomologyClass F (W := {(α : ℤ)}) (hWα α)
          (fun _ => V α) (-1)) =
        ∑ j ∈ Finset.range (D + 1),
          LaurentPolynomial.T (-(j : ℤ)) ⊗ₜ[ℂ] (((α : ℂ)⁻¹) ^ j • c α j) := by
    rw [hΦ_eval _ (hsingle_deg α)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsingleCoeff α j]
  have hC_mul_T_tmul (a : ℂ) (k : ℤ) (h : H) :
      (LaurentPolynomial.C a * LaurentPolynomial.T k) ⊗ₜ[ℂ] h =
        LaurentPolynomial.T k ⊗ₜ[ℂ] (a • h) := by
    have hsmul : LaurentPolynomial.C a * LaurentPolynomial.T k =
        a • LaurentPolynomial.T k := by
      rw [Algebra.smul_def a (LaurentPolynomial.T k), LaurentPolynomial.algebraMap_apply]
      simp
    rw [hsmul]
    exact TensorProduct.smul_tmul a (LaurentPolynomial.T k) h
  have hfactor (α : W) :
      (equivariantEulerFactor (α : ℤ) (r α : ℤ) ⊗ₜ[ℂ] (1 : H)) *
        Φ (twistCohomologyClass F (W := {(α : ℤ)}) (hWα α)
          (fun _ => V α) (-1))
      = TauCeti.toLaurentTensor ℂ H (qfactor α) := by
    have hRHS : TauCeti.toLaurentTensor ℂ H (qfactor α) =
        ∑ i ∈ Finset.range (r α + 1),
          LaurentPolynomial.T ((r α - i : ℕ) : ℤ) ⊗ₜ[ℂ]
            ((((α : ℤ) : ℂ) ^ (r α - i)) • c α i) := by
      dsimp only [qfactor]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => hto _ _
    have hterm (j : ℕ) :
        (equivariantEulerFactor (α : ℤ) (r α : ℤ) ⊗ₜ[ℂ] (1 : H)) *
          (LaurentPolynomial.T (-(j : ℤ)) ⊗ₜ[ℂ]
            (((α : ℂ)⁻¹) ^ j • c α j)) =
        LaurentPolynomial.T ((r α : ℤ) - (j : ℤ)) ⊗ₜ[ℂ]
          ((((α : ℤ) : ℂ) ^ ((r α : ℤ) - (j : ℤ))) • c α j) := by
      rw [equivariantEulerFactor_def, Algebra.TensorProduct.tmul_mul_tmul]
      have hT : (LaurentPolynomial.T (r α : ℤ) : LaurentPolynomial ℂ) *
          LaurentPolynomial.T (-(j : ℤ)) =
          LaurentPolynomial.T ((r α : ℤ) - (j : ℤ)) := by
        rw [← LaurentPolynomial.T_add]
        congr 1
      have hscal : (((α : ℤ) : ℂ) ^ (r α : ℤ)) * (((α : ℂ)⁻¹) ^ j) =
          (((α : ℤ) : ℂ) ^ ((r α : ℤ) - (j : ℤ))) := by
        have hne : (((α : ℤ) : ℂ)) ≠ 0 := by
          exact_mod_cast hα_ne α
        rw [zpow_sub₀ hne, div_eq_mul_inv]
        congr 1
        rw [inv_pow, ← zpow_natCast (((α : ℤ) : ℂ)) j]
      calc
        ((LaurentPolynomial.C (((α : ℤ) : ℂ) ^ (r α : ℤ)) *
              LaurentPolynomial.T (r α : ℤ)) * LaurentPolynomial.T (-(j : ℤ))) ⊗ₜ[ℂ]
            ((1 : H) * (((α : ℂ)⁻¹) ^ j • c α j))
            = (LaurentPolynomial.C (((α : ℤ) : ℂ) ^ (r α : ℤ)) *
                (LaurentPolynomial.T (r α : ℤ) * LaurentPolynomial.T (-(j : ℤ)))) ⊗ₜ[ℂ]
                (((α : ℂ)⁻¹) ^ j • c α j) := by
                rw [mul_assoc, one_mul]
          _ = (LaurentPolynomial.C (((α : ℤ) : ℂ) ^ (r α : ℤ)) *
                LaurentPolynomial.T ((r α : ℤ) - (j : ℤ))) ⊗ₜ[ℂ]
                (((α : ℂ)⁻¹) ^ j • c α j) := by
                rw [hT]
          _ = LaurentPolynomial.T ((r α : ℤ) - (j : ℤ)) ⊗ₜ[ℂ]
                ((((α : ℤ) : ℂ) ^ (r α : ℤ)) • (((α : ℂ)⁻¹) ^ j • c α j)) := by
                exact hC_mul_T_tmul _ _ _
          _ = LaurentPolynomial.T ((r α : ℤ) - (j : ℤ)) ⊗ₜ[ℂ]
                (((((α : ℤ) : ℂ) ^ (r α : ℤ)) * (((α : ℂ)⁻¹) ^ j)) • c α j) := by
                rw [smul_smul]
          _ = _ := by rw [hscal]
    have hRHS' : TauCeti.toLaurentTensor ℂ H (qfactor α) =
        ∑ i ∈ Finset.range (r α + 1),
          LaurentPolynomial.T ((r α : ℤ) - (i : ℤ)) ⊗ₜ[ℂ]
            ((((α : ℤ) : ℂ) ^ ((r α : ℤ) - (i : ℤ))) • c α i) := by
      rw [hRHS]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ r α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hri : (r α : ℤ) - (i : ℤ) = ((r α - i : ℕ) : ℤ) := by omega
      rw [← zpow_natCast (((α : ℤ) : ℂ)) (r α - i), ← hri]
    let M := max D (r α) + 1
    have hL_ext :
        ∑ j ∈ Finset.range (D + 1),
          (LaurentPolynomial.T ((r α : ℤ) - (j : ℤ)) : LaurentPolynomial ℂ) ⊗ₜ[ℂ]
            ((((α : ℤ) : ℂ) ^ ((r α : ℤ) - (j : ℤ))) • c α j)
        = ∑ j ∈ Finset.range M,
          (LaurentPolynomial.T ((r α : ℤ) - (j : ℤ)) : LaurentPolynomial ℂ) ⊗ₜ[ℂ]
            ((((α : ℤ) : ℂ) ^ ((r α : ℤ) - (j : ℤ))) • c α j) := by
      refine Finset.sum_subset (Finset.range_mono (by dsimp [M]; omega)) ?_
      intro j _ hj
      have hjd : D < j := by
        simp only [Finset.mem_range] at hj
        omega
      rw [hc_zero_dim α j hjd]
      simp
    have hR_ext :
        ∑ i ∈ Finset.range (r α + 1),
          (LaurentPolynomial.T ((r α : ℤ) - (i : ℤ)) : LaurentPolynomial ℂ) ⊗ₜ[ℂ]
            ((((α : ℤ) : ℂ) ^ ((r α : ℤ) - (i : ℤ))) • c α i)
        = ∑ i ∈ Finset.range M,
          (LaurentPolynomial.T ((r α : ℤ) - (i : ℤ)) : LaurentPolynomial ℂ) ⊗ₜ[ℂ]
            ((((α : ℤ) : ℂ) ^ ((r α : ℤ) - (i : ℤ))) • c α i) := by
      refine Finset.sum_subset (Finset.range_mono (by dsimp [M]; omega)) ?_
      intro i _ hi
      have hir : r α < i := by
        simp only [Finset.mem_range] at hi
        omega
      rw [hc_zero_rank α i hir]
      simp
    rw [hΦ_single α, Finset.mul_sum]
    simp_rw [hterm]
    rw [hRHS', hL_ext, hR_ext]
  let P : LaurentPolynomial ℂ :=
    (l.map fun α : W => equivariantEulerFactor (α : ℤ) (r α : ℤ)).prod
  have hPprod :
      (∏ α : W, equivariantEulerFactor (α : ℤ) (r α : ℤ)) = P := by
    dsimp only [P, l]
    rw [← List.prod_toFinset (fun α : W => equivariantEulerFactor (α : ℤ) (r α : ℤ))
      (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hPscalar :
      (∏ α : W, equivariantEulerFactor (α : ℤ) (QRR.bundleRank F (V α) : ℤ)) = P := by
    rw [← hPprod]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [hbundleRank α]
  have hP_inc : algebraMap (LaurentPolynomial ℂ) A P =
      (l.map fun α : W =>
        (equivariantEulerFactor (α : ℤ) (r α : ℤ) ⊗ₜ[ℂ] (1 : H))).prod := by
    have h1 : algebraMap (LaurentPolynomial ℂ) A P = P ⊗ₜ[ℂ] (1 : H) := by
      rw [Algebra.TensorProduct.algebraMap_apply]
      simp
    rw [h1]
    dsimp only [P]
    let incL := Algebra.TensorProduct.includeLeft (R := ℂ)
      (S := LaurentPolynomial ℂ) (A := LaurentPolynomial ℂ) (B := H)
    have hinc : ∀ x : LaurentPolynomial ℂ, incL x = x ⊗ₜ[ℂ] (1 : H) := by
      intro x
      exact Algebra.TensorProduct.includeLeft_apply x
    rw [← hinc ((l.map fun α : W => equivariantEulerFactor (α : ℤ) (r α : ℤ)).prod)]
    rw [← List.prod_hom (l.map fun α : W => equivariantEulerFactor (α : ℤ) (r α : ℤ))
      incL]
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro α _
    exact hinc (equivariantEulerFactor (α : ℤ) (r α : ℤ))
  have hcentral_factor : ∀ (α : W) (y : A),
      Commute (equivariantEulerFactor (α : ℤ) (r α : ℤ) ⊗ₜ[ℂ] (1 : H)) y := by
    intro α y
    have heq : (equivariantEulerFactor (α : ℤ) (r α : ℤ) ⊗ₜ[ℂ] (1 : H)) =
        algebraMap (LaurentPolynomial ℂ) A (equivariantEulerFactor (α : ℤ) (r α : ℤ)) := by
      rw [Algebra.TensorProduct.algebraMap_apply]
      simp
    rw [heq]
    exact Algebra.commutes _ y
  have hprod_mul (m : List W) (q x : W → A)
      (hq : ∀ i, ∀ y, Commute (q i) y) :
      (m.map q).prod * (m.map x).prod = (m.map fun i => q i * x i).prod := by
    induction m with
    | nil => simp
    | cons i m ih =>
      simp only [List.map_cons, List.prod_cons]
      have hc : Commute (m.map q).prod (x i) :=
        Commute.list_prod_left (m.map q) (x i) (by
          intro y hy
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
          exact hq j (x i))
      calc
        (q i * (m.map q).prod) * (x i * (m.map x).prod)
          = (q i * x i) * ((m.map q).prod * (m.map x).prod) :=
              hc.mul_mul_mul_comm (q i) ((m.map x).prod)
        _ = (q i * x i) * (m.map fun j => q j * x j).prod := by rw [ih]
  have hP_tensor : (P ⊗ₜ[ℂ] (1 : H)) =
      (l.map fun α : W =>
        (equivariantEulerFactor (α : ℤ) (r α : ℤ) ⊗ₜ[ℂ] (1 : H))).prod := by
    rw [← hP_inc, Algebra.TensorProduct.algebraMap_apply]
    simp
  have hEuler : equivariantEulerClass F hW V = TauCeti.toLaurentTensor ℂ H Q := by
    rw [equivariantEulerClass_def (F := F) (V := V) hW, hPscalar, hInv, hΦ_prod]
    rw [← Algebra.TensorProduct.tmul_one_mul_eq_smul P
      ((l.map fun α : W => Φ (twistCohomologyClass F (W := {(α : ℤ)}) (hWα α)
        (fun _ => V α) (-1))).prod)]
    rw [hP_tensor]
    rw [hprod_mul l
      (fun α : W => equivariantEulerFactor (α : ℤ) (r α : ℤ) ⊗ₜ[ℂ] (1 : H))
      (fun α : W => Φ (twistCohomologyClass F (W := {(α : ℤ)}) (hWα α)
        (fun _ => V α) (-1)))
      (fun α => hcentral_factor α)]
    dsimp only [Q]
    rw [map_list_prod (TauCeti.toLaurentTensor ℂ H) (l.map qfactor)]
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro α _
    exact hfactor α
  have hR : gradedBundleEquivariantEulerClass F W V = Polynomial.toLaurent Q := by
    rw [gradedBundleEquivariantEulerClass_list_prod]
    dsimp only [Q, qfactor]
    rw [map_list_prod]
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro α _
    dsimp only [Function.comp_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Polynomial.toLaurent_C_mul_X_pow (r α - i)
      ((((α : ℤ) : ℂ) ^ (r α - i)) • c α i)).symm
  rw [hEuler, hR]
  by_cases hp : 0 ≤ p
  · let n : ℕ := p.toNat
    have hpn : (n : ℤ) = p := by
      dsimp only [n]
      exact Int.toNat_of_nonneg hp
    rw [← hpn]
    rw [TauCeti.laurentTensorCoeff_toLaurentTensor_apply_natCast Q n,
      LaurentPolynomial.coeff_toLaurent_natCast Q n]
  · have hneg : p < 0 := by omega
    rw [TauCeti.laurentTensorCoeff_toLaurentTensor_apply_of_neg Q hneg]
    have hzero : (Polynomial.toLaurent Q).coeff p = 0 := by
      rw [LaurentPolynomial.coeff_toLaurent]
      exact Finsupp.mapDomain_of_notMem_range _ p (by
        rintro ⟨m, hm⟩
        have hm' : (m : ℤ) = p := by simpa using hm
        have : (0 : ℤ) ≤ p := hm' ▸ Int.natCast_nonneg m
        omega)
    rw [hzero]

end HodgeAtoms
