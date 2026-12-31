module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.map
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.linear
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.HahnSeries.Map

public noncomputable section

namespace HodgeAtoms

theorem centerSeries_equivariant_of_ringEquiv
    (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (σ : OrdinaryCohomologyRing F ℂ ≃ₐ[ℂ] OrdinaryCohomologyRing F ℂ)
    (hch : ∀ i, AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom (ch i).1 = (ch i).1)
    (tail : ℤ → OrdinaryCohomologyRing F ℂ)
    (htail : ∀ k : ℕ, σ (tail k) = tail k)
    {K : Type*} (C : K → ℤ → Polynomial (OrdinaryCohomologyRing F ℂ))
    (input : K → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (stride amp : ℤ) (κ : ℂ)
    (hC : ∀ i k,
      let tailSeries : PowerSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
        PowerSeries.mk fun a : ℕ => LaurentPolynomial.C (tail a) * LaurentPolynomial.T (-1)
      let Em : PowerSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
        PowerSeries.mk fun a : ℕ => ∑ e ∈ Finset.range (a + 1), (e.factorial : ℂ)⁻¹ •
          PowerSeries.coeff a ((-tailSeries) ^ e)
      Polynomial.toLaurent (C i k) =
        if stride ∣ k - amp then
          κ • (HahnSeries.ofPowerSeries ℤ _ Em *
            cohomologicalCenterChernGaussian F r hr j ch (input i)).coeff ((k - amp) /
              stride)
        else 0)
    (v v' : K →₀ ℂ)
    (hinput : (v.sum fun i a => a • input i).map
        (AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom) =
      v'.sum fun i a => a • input i)
    (k : ℤ) (m : ℕ) :
    σ (v.sum fun i a => a • (C i k).coeff m) = v'.sum fun i a => a • (C i k).coeff m := by
  let H := OrdinaryCohomologyRing F ℂ
  let A := LaurentPolynomial H
  let s : A →+* A := AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom
  let T : PowerSeries A := PowerSeries.mk fun a : ℕ =>
    LaurentPolynomial.C (tail a) * LaurentPolynomial.T (-1)
  let E : PowerSeries A := PowerSeries.mk fun a =>
    ∑ e ∈ Finset.range (a + 1), (e.factorial : ℂ)⁻¹ • PowerSeries.coeff a ((-T) ^ e)
  let L := HahnSeries.ofPowerSeries ℤ A E
  let G := cohomologicalCenterChernGaussian F r hr j ch
  let q := (k - amp) / stride
  have hs (c : ℂ) (x : A) : s (c • x) = c • s x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    change s (LaurentPolynomial.C (algebraMap ℂ H c)) = LaurentPolynomial.C (algebraMap ℂ H c)
    unfold s
    rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single,
      LaurentPolynomial.single_eq_C]
    exact congrArg LaurentPolynomial.C (σ.commutes c)
  have hT : PowerSeries.map s T = T := by
    apply PowerSeries.ext
    intro a
    unfold T
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk,
      ← LaurentPolynomial.single_eq_C_mul_T]
    unfold s
    rw [AddMonoidAlgebra.mapRingHom_single]
    exact congrArg (AddMonoidAlgebra.single (-1)) (htail a)
  have hL : HahnSeries.mapRingHom s L = L := by
    apply HahnSeries.ext
    funext t
    rw [HahnSeries.coeff_mapRingHom]
    by_cases ht : t < 0
    · have hz : L.coeff t = 0 := by
        unfold L
        rw [HahnSeries.ofPowerSeries_apply]
        refine HahnSeries.embDomain_notin_image_support ?_
        rintro ⟨i, _, hi⟩
        change (i : ℤ) = t at hi
        omega
      rw [hz, map_zero]
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ℤ) = t := ⟨_, Int.toNat_of_nonneg (le_of_not_gt ht)⟩
      unfold L E
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hs, ← PowerSeries.coeff_map, map_pow, map_neg, hT]
  by_cases hd : stride ∣ k - amp
  · obtain ⟨ha, hm⟩ := cohomologicalCenterChernGaussian_linear F r hr j ch
    let f : LaurentSeries A →ₗ[ℂ] H :=
      { toFun := fun x => (κ • (L * G x).coeff q).coeff (m : ℤ)
        map_add' := by
          intro x y
          unfold G
          rw [ha, mul_add, HahnSeries.coeff_add, smul_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply]
        map_smul' := by
          intro c x
          unfold G
          rw [hm, mul_smul_comm, HahnSeries.coeff_smul, smul_comm κ c,
            AddMonoidAlgebra.coeff_smul_apply]
          rfl }
    have hw (w : K →₀ ℂ) : (w.sum fun i a => a • (C i k).coeff m) =
        f (w.sum fun i a => a • input i) := by
      unfold Finsupp.sum
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      refine congrArg (fun x => w i • x) ?_
      refine (LaurentPolynomial.coeff_toLaurent_natCast (C i k) m).symm.trans ?_
      exact congrArg (fun z : A => z.coeff (m : ℤ)) ((hC i k).trans (ite_eq_left hd))
    rw [hw, hw]
    let x := v.sum fun i a => a • input i
    let y := v'.sum fun i a => a • input i
    have hG : HahnSeries.mapRingHom s (G x) = G y := by
      apply HahnSeries.ext
      funext t
      rw [HahnSeries.coeff_mapRingHom]
      exact (cohomologicalCenterChernGaussian_map F σ r hr j ch hch x t).trans
        (congrArg (fun z => (G z).coeff t) hinput)
    have heq : s (κ • (L * G x).coeff q) = κ • (L * G y).coeff q := by
      rw [hs, ← HahnSeries.coeff_mapRingHom, map_mul, hL, hG]
    have hm' := congrArg (fun z : A => z.coeff (m : ℤ)) heq
    dsimp only [s] at hm'
    rw [AddMonoidAlgebra.coeff_mapRingHom] at hm'
    exact hm'
  · have hz (i : K) : C i k = 0 := by
      apply Polynomial.toLaurent_injective
      rw [hC, ite_eq_right hd, map_zero]
    simp [hz]

end HodgeAtoms
