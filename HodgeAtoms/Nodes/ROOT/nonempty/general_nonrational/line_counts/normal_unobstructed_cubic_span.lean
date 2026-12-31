module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.Polynomial.DegreeLT

@[expose] public section

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.line_counts.normal_unobstructed_cubic_span"]
theorem binaryQuadraticCubicSpan
    (A B : MvPolynomial (Fin 2) ℂ)
    (hA : A.IsHomogeneous 2) (hB : B.IsHomogeneous 2)
    (hbase : ∀ s t : ℂ, (s, t) ≠ (0, 0) →
      MvPolynomial.eval (fun k => if k = 0 then s else t) A ≠ 0 ∨
      MvPolynomial.eval (fun k => if k = 0 then s else t) B ≠ 0) :
    ∀ p : MvPolynomial (Fin 2) ℂ, p.IsHomogeneous 3 →
      ∃ l₁ l₂ : MvPolynomial (Fin 2) ℂ,
        l₁.IsHomogeneous 1 ∧ l₂.IsHomogeneous 1 ∧
          p = l₁ * A + l₂ * B := by
  classical
  intro p hp
  let pA : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, 1] A
  let pB : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, 1] B
  let pC : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, 1] p
  have hpAdeg : pA.natDegree ≤ 2 := by
    simpa [pA] using hA.natDegree_aeval_le (fun i => by fin_cases i <;> simp)
  have hpBdeg : pB.natDegree ≤ 2 := by
    simpa [pB] using hB.natDegree_aeval_le (fun i => by fin_cases i <;> simp)
  have hpCdeg : pC.natDegree ≤ 3 := by
    simpa [pC] using hp.natDegree_aeval_le (fun i => by fin_cases i <;> simp)
  have hroot : ∀ x : ℂ, Polynomial.eval x pA ≠ 0 ∨ Polynomial.eval x pB ≠ 0 := by
    intro x
    have hx := hbase x 1 (by simp)
    have hpoint : (fun k : Fin 2 => if k = 0 then x else 1) = ![x, 1] := by
      funext k
      fin_cases k <;> simp
    have hevalA : Polynomial.eval x pA = MvPolynomial.eval ![x, 1] A := by
      calc
        Polynomial.eval x pA = Polynomial.aeval x pA := by simp
        _ = MvPolynomial.eval ![x, 1] A := by
          change Polynomial.aeval x (MvPolynomial.aeval ![Polynomial.X, 1] A) = _
          rw [MvPolynomial.comp_aeval_apply]
          have hfun : (fun i : Fin 2 =>
              (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] ℂ) (![Polynomial.X, 1] i)) = ![x, 1] := by
            funext i
            fin_cases i <;> simp
          rw [hfun]
          simp
    have hevalB : Polynomial.eval x pB = MvPolynomial.eval ![x, 1] B := by
      calc
        Polynomial.eval x pB = Polynomial.aeval x pB := by simp
        _ = MvPolynomial.eval ![x, 1] B := by
          change Polynomial.aeval x (MvPolynomial.aeval ![Polynomial.X, 1] B) = _
          rw [MvPolynomial.comp_aeval_apply]
          have hfun : (fun i : Fin 2 =>
              (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] ℂ) (![Polynomial.X, 1] i)) = ![x, 1] := by
            funext i
            fin_cases i <;> simp
          rw [hfun]
          simp
    have hx' : MvPolynomial.eval ![x, 1] A ≠ 0 ∨ MvPolynomial.eval ![x, 1] B ≠ 0 := by
      simpa [hpoint] using hx
    rcases hx' with hxA | hxB
    · left
      rw [hevalA]
      exact hxA
    · right
      rw [hevalB]
      exact hxB
  have hcop : IsCoprime pA pB :=
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ pA pB).2 (by
      intro x
      simpa using hroot x)
  have hhomA : pA.homogenize 2 = A := by
    exact Polynomial.homogenize_eq_of_isHomogeneous hA rfl
  have hhomB : pB.homogenize 2 = B := by
    exact Polynomial.homogenize_eq_of_isHomogeneous hB rfl
  have hAcoeff : A.coeff (Finsupp.single (0 : Fin 2) 2) = pA.coeff 2 := by
    rw [← hhomA, Polynomial.coeff_homogenize]
    simp
  have hBcoeff : B.coeff (Finsupp.single (0 : Fin 2) 2) = pB.coeff 2 := by
    rw [← hhomB, Polynomial.coeff_homogenize]
    simp
  have hvinf : ![(1 : ℂ), 0] = Pi.single (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;> simp
  have hAinf : MvPolynomial.eval ![1, 0] A = pA.coeff 2 := by
    calc
      MvPolynomial.eval ![1, 0] A = MvPolynomial.eval (Pi.single (0 : Fin 2) 1) A := by
        exact congrArg (fun v => MvPolynomial.eval v A) hvinf
      _ = A.coeff (Finsupp.single (0 : Fin 2) 2) :=
        (hA.coeff_single_eq_eval (0 : Fin 2)).symm
      _ = pA.coeff 2 := hAcoeff
  have hBinf : MvPolynomial.eval ![1, 0] B = pB.coeff 2 := by
    calc
      MvPolynomial.eval ![1, 0] B = MvPolynomial.eval (Pi.single (0 : Fin 2) 1) B := by
        exact congrArg (fun v => MvPolynomial.eval v B) hvinf
      _ = B.coeff (Finsupp.single (0 : Fin 2) 2) :=
        (hB.coeff_single_eq_eval (0 : Fin 2)).symm
      _ = pB.coeff 2 := hBcoeff
  have htop : pA.natDegree = 2 ∨ pB.natDegree = 2 := by
    have hInfinityRaw := hbase (1 : ℂ) 0 (by norm_num)
    have hpointInfinity :
        (fun k : Fin 2 => if k = 0 then (1 : ℂ) else 0) = ![(1 : ℂ), 0] := by
      funext k
      fin_cases k <;> simp
    have hInfinity :
        MvPolynomial.eval ![(1 : ℂ), 0] A ≠ 0 ∨ MvPolynomial.eval ![(1 : ℂ), 0] B ≠ 0 := by
      simpa [hpointInfinity] using hInfinityRaw
    rcases hInfinity with hAAtInfinity | hBAtInfinity
    · left
      by_contra hne
      have hlt : pA.natDegree < 2 := by omega
      have hcoeff : pA.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [hAinf, hcoeff] at hAAtInfinity
      exact hAAtInfinity rfl
    · right
      by_contra hne
      have hlt : pB.natDegree < 2 := by omega
      have hcoeff : pB.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [hBinf, hcoeff] at hBAtInfinity
      exact hBAtInfinity rfl
  let qAbar : Polynomial ℂ := if pA.natDegree = 2 then pA else pA + pB
  let qBbar : Polynomial ℂ := if pB.natDegree = 2 then pB else pA + pB
  let qA : MvPolynomial (Fin 2) ℂ := if pA.natDegree = 2 then A else A + B
  let qB : MvPolynomial (Fin 2) ℂ := if pB.natDegree = 2 then B else A + B
  have hqAeval : MvPolynomial.aeval ![Polynomial.X, 1] qA = qAbar := by
    by_cases h : pA.natDegree = 2 <;> simp [qA, qAbar, h, pA, pB]
  have hqBeval : MvPolynomial.aeval ![Polynomial.X, 1] qB = qBbar := by
    by_cases h : pB.natDegree = 2 <;> simp [qB, qBbar, h, pA, pB]
  have hqAhom : qA.IsHomogeneous 2 := by
    by_cases h : pA.natDegree = 2
    · simpa [qA, h] using hA
    · simpa [qA, h] using hA.add hB
  have hqBhom : qB.IsHomogeneous 2 := by
    by_cases h : pB.natDegree = 2
    · simpa [qB, h] using hB
    · simpa [qB, h] using hA.add hB
  have hqAhomogenize : qAbar.homogenize 2 = qA :=
    Polynomial.homogenize_eq_of_isHomogeneous hqAhom hqAeval
  have hqBhomogenize : qBbar.homogenize 2 = qB :=
    Polynomial.homogenize_eq_of_isHomogeneous hqBhom hqBeval
  have hpAcoeffNe (hA2 : pA.natDegree = 2) : pA.coeff 2 ≠ 0 := by
    have hpAne : pA ≠ 0 := by
      intro hz
      simp [hz] at hA2
    rw [← hA2, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hpAne
  have hpBcoeffNe (hB2 : pB.natDegree = 2) : pB.coeff 2 ≠ 0 := by
    have hpBne : pB ≠ 0 := by
      intro hz
      simp [hz] at hB2
    rw [← hB2, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hpBne
  have hqAcoeffNe : qAbar.coeff 2 ≠ 0 := by
    by_cases h : pA.natDegree = 2
    · simpa [qAbar, h] using hpAcoeffNe h
    · have hB2 := htop.resolve_left h
      have hAcoeff0 : pA.coeff 2 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simpa [qAbar, h, hAcoeff0] using hpBcoeffNe hB2
  have hqBcoeffNe : qBbar.coeff 2 ≠ 0 := by
    by_cases h : pB.natDegree = 2
    · simpa [qBbar, h] using hpBcoeffNe h
    · have hA2 := htop.resolve_right h
      have hBcoeff0 : pB.coeff 2 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simpa [qBbar, h, hBcoeff0] using hpAcoeffNe hA2
  have hqAdegLe : qAbar.natDegree ≤ 2 := by
    by_cases h : pA.natDegree = 2
    · simpa [qAbar, h] using hpAdeg
    · simpa [qAbar, h] using
        (Polynomial.natDegree_add_le_of_degree_le hpAdeg hpBdeg)
  have hqBdegLe : qBbar.natDegree ≤ 2 := by
    by_cases h : pB.natDegree = 2
    · simpa [qBbar, h] using hpBdeg
    · simpa [qBbar, h] using
        (Polynomial.natDegree_add_le_of_degree_le hpAdeg hpBdeg)
  have hqAdeg : qAbar.natDegree = 2 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hqAdegLe hqAcoeffNe
  have hqBdeg : qBbar.natDegree = 2 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hqBdegLe hqBcoeffNe
  have hqcop : IsCoprime qAbar qBbar := by
    rcases hcop with ⟨u, v, huv⟩
    by_cases hA2 : pA.natDegree = 2
    · by_cases hB2 : pB.natDegree = 2
      · refine ⟨u, v, ?_⟩
        simpa [qAbar, qBbar, hA2, hB2] using huv
      · refine ⟨u - v, v, ?_⟩
        simp only [qAbar, qBbar, if_pos hA2, if_neg hB2]
        linear_combination huv
    · have hB2 : pB.natDegree = 2 := htop.resolve_left hA2
      refine ⟨u, v - u, ?_⟩
      simp only [qAbar, qBbar, if_neg hA2, if_pos hB2]
      linear_combination huv
  have hqAne : qAbar ≠ 0 := by
    intro hz
    simp [hz] at hqAdeg
  let qAm : Polynomial ℂ := qAbar * Polynomial.C (qAbar.leadingCoeff)⁻¹
  have hqAmMonic : qAm.Monic := by
    simpa [qAm] using Polynomial.monic_mul_leadingCoeff_inv hqAne
  have hqAmdeg : qAm.natDegree = 2 := by
    dsimp [qAm]
    rw [Polynomial.natDegree_mul_C (by
      simp [Polynomial.leadingCoeff_ne_zero.mpr hqAne])]
    exact hqAdeg
  have hscalarUnit : IsUnit (Polynomial.C (qAbar.leadingCoeff)⁻¹) := by
    rw [Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr (by
      simp [Polynomial.leadingCoeff_ne_zero.mpr hqAne])
  have hqAmEq : qAm = Polynomial.C (qAbar.leadingCoeff)⁻¹ * qAbar := by
    dsimp [qAm]
    rw [mul_comm]
  have hqcopNorm : IsCoprime qAm qBbar := by
    rw [hqAmEq]
    exact (isCoprime_mul_unit_left_left hscalarUnit qAbar qBbar).2 hqcop
  have hpCmem : pC ∈ Polynomial.degreeLT ℂ 4 := by
    rw [Polynomial.mem_degreeLT_succ_iff_natDegree_le]
    exact hpCdeg
  have hpCmem' : pC ∈ Polynomial.degreeLT ℂ (qAm.natDegree + qBbar.natDegree) := by
    simpa [hqAmdeg, hqBdeg] using hpCmem
  obtain ⟨a, b, ha, hb, hab⟩ :=
    IsCoprime.exists_mem_degreeLT_mul_add_mul_eq hqcopNorm hqAmMonic hpCmem'
  have haLe : a.natDegree ≤ 1 := by
    have hmem : a ∈ Polynomial.degreeLT ℂ 2 := by simpa [hqAmdeg] using ha
    rw [Polynomial.mem_degreeLT_succ_iff_natDegree_le] at hmem
    exact hmem
  have hbLe : b.natDegree ≤ 1 := by
    have hmem : b ∈ Polynomial.degreeLT ℂ 2 := by simpa [hqBdeg] using hb
    rw [Polynomial.mem_degreeLT_succ_iff_natDegree_le] at hmem
    exact hmem
  let b' : Polynomial ℂ := Polynomial.C (qAbar.leadingCoeff)⁻¹ * b
  have hb'Le : b'.natDegree ≤ 1 := by
    dsimp [b']
    calc
      (Polynomial.C (qAbar.leadingCoeff)⁻¹ * b).natDegree =
          (b * Polynomial.C (qAbar.leadingCoeff)⁻¹).natDegree := by rw [mul_comm]
      _ ≤ b.natDegree := Polynomial.natDegree_mul_C_le b _
      _ ≤ 1 := hbLe
  have hab' : qAbar * b' + qBbar * a = pC := by
    calc
      qAbar * b' + qBbar * a =
          qAm * b + qBbar * a := by
        dsimp [b', qAm]
        ring
      _ = pC := hab
  have hsumHom : pC.homogenize 3 =
      qAbar.homogenize 2 * b'.homogenize 1 + qBbar.homogenize 2 * a.homogenize 1 := by
    calc
      pC.homogenize 3 = (qAbar * b' + qBbar * a).homogenize 3 := by rw [hab']
      _ = (qAbar * b').homogenize 3 + (qBbar * a).homogenize 3 :=
        Polynomial.homogenize_add _ _ _
      _ = qAbar.homogenize 2 * b'.homogenize 1 + qBbar.homogenize 2 * a.homogenize 1 := by
        rw [Polynomial.homogenize_mul qAbar b' (m := 2) (n := 1) (by omega) hb'Le,
          Polynomial.homogenize_mul qBbar a (m := 2) (n := 1) (by omega) haLe]
  have hhomP : pC.homogenize 3 = p :=
    Polynomial.homogenize_eq_of_isHomogeneous hp rfl
  have hpHom : p = qA * b'.homogenize 1 + qB * a.homogenize 1 := by
    calc
      p = pC.homogenize 3 := hhomP.symm
      _ = qAbar.homogenize 2 * b'.homogenize 1 + qBbar.homogenize 2 * a.homogenize 1 := hsumHom
      _ = qA * b'.homogenize 1 + qB * a.homogenize 1 := by rw [hqAhomogenize, hqBhomogenize]
  have hb'Hom : (b'.homogenize 1).IsHomogeneous 1 :=
    Polynomial.isHomogeneous_homogenize (n := 1) b'
  have haHom : (a.homogenize 1).IsHomogeneous 1 :=
    Polynomial.isHomogeneous_homogenize (n := 1) a
  by_cases hA2 : pA.natDegree = 2
  · by_cases hB2 : pB.natDegree = 2
    · refine ⟨b'.homogenize 1, a.homogenize 1, hb'Hom, haHom, ?_⟩
      calc
        p = qA * b'.homogenize 1 + qB * a.homogenize 1 := hpHom
        _ = b'.homogenize 1 * A + a.homogenize 1 * B := by
          simp [qA, qB, hA2, hB2, mul_comm]
    · refine ⟨b'.homogenize 1 + a.homogenize 1, a.homogenize 1,
        hb'Hom.add haHom, haHom, ?_⟩
      calc
        p = qA * b'.homogenize 1 + qB * a.homogenize 1 := hpHom
        _ = (b'.homogenize 1 + a.homogenize 1) * A + a.homogenize 1 * B := by
          simp [qA, qB, hA2, hB2]
          ring
  · have hB2 : pB.natDegree = 2 := htop.resolve_left hA2
    refine ⟨b'.homogenize 1, b'.homogenize 1 + a.homogenize 1,
      hb'Hom, hb'Hom.add haHom, ?_⟩
    calc
      p = qA * b'.homogenize 1 + qB * a.homogenize 1 := hpHom
      _ = b'.homogenize 1 * A + (b'.homogenize 1 + a.homogenize 1) * B := by
        simp [qA, qB, hA2, hB2]
        ring

end HodgeAtoms
