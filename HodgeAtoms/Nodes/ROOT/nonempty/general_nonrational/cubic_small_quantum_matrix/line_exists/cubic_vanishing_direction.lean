module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.CommonZero
import TauCeti.RingTheory.MvPolynomial.OrderAt

@[expose] public section

namespace HodgeAtoms

/-- A vanishing direction for a cubic through a point on it. -/
@[blueprint "cubic_vanishing_direction"]
theorem cubicVanishingDirection (F : MvPolynomial (Fin 6) ℂ) (hF : F.IsHomogeneous 3)
    (p : Fin 6 → ℂ) (hp : p ≠ 0) (hpF : MvPolynomial.eval p F = 0) :
    ∃ v : Fin 6 → ℂ, (¬ ∃ a : ℂ, v = a • p) ∧
      ∀ a b : ℂ, MvPolynomial.eval (a • p + b • v) F = 0 := by
  classical
  have hp_index : ∃ j, p j ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (funext h)
  obtain ⟨j, hpj⟩ := hp_index
  let T := MvPolynomial.taylor p F
  let H1 := MvPolynomial.homogeneousComponent 1 T
  let H2 := MvPolynomial.homogeneousComponent 2 T
  let H3 := MvPolynomial.homogeneousComponent 3 T
  have hH1hom : H1.IsHomogeneous 1 := by
    exact MvPolynomial.homogeneousComponent_isHomogeneous 1 T
  have hH2hom : H2.IsHomogeneous 2 := by
    exact MvPolynomial.homogeneousComponent_isHomogeneous 2 T
  have hH3hom : H3.IsHomogeneous 3 := by
    exact MvPolynomial.homogeneousComponent_isHomogeneous 3 T
  have hc1 : MvPolynomial.constantCoeff H1 = 0 :=
    MvPolynomial.IsHomogeneous.constantCoeff_eq_zero hH1hom (by norm_num)
  have hc2 : MvPolynomial.constantCoeff H2 = 0 :=
    MvPolynomial.IsHomogeneous.constantCoeff_eq_zero hH2hom (by norm_num)
  have hc3 : MvPolynomial.constantCoeff H3 = 0 :=
    MvPolynomial.IsHomogeneous.constantCoeff_eq_zero hH3hom (by norm_num)
  have hcF : MvPolynomial.constantCoeff F = 0 :=
    MvPolynomial.IsHomogeneous.constantCoeff_eq_zero hF (by norm_num)
  let f : Fin 5 → MvPolynomial (Fin 6) ℂ := ![H1, H2, H3, MvPolynomial.X j, F]
  let S := Finset.univ.image f
  have hScard : S.card < Nat.card (Fin 6) := by
    calc
      S.card ≤ Finset.univ.card := Finset.card_image_le
      _ = 5 := by simp
      _ < Nat.card (Fin 6) := by simp
  have hSzero : ∀ q ∈ S, MvPolynomial.constantCoeff q = 0 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, -, rfl⟩
    fin_cases i <;> simp [f, hc1, hc2, hc3, hcF]
  obtain ⟨v, hv, hvS⟩ :=
    MvPolynomial.exists_ne_zero_forall_aeval_eq_zero (K := ℂ) (σ := Fin 6) (k := ℂ)
      hScard hSzero
  have hH1mem : H1 ∈ S := by
    dsimp [S]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f]⟩
  have hH2mem : H2 ∈ S := by
    dsimp [S]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp [f]⟩
  have hH3mem : H3 ∈ S := by
    dsimp [S]
    exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, by simp [f]⟩
  have hXmem : MvPolynomial.X j ∈ S := by
    dsimp [S]
    exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, by simp [f]⟩
  have hFmem : F ∈ S := by
    dsimp [S]
    exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, by simp [f]⟩
  have hH1eval : MvPolynomial.eval v H1 = 0 := by
    simpa using hvS H1 hH1mem
  have hH2eval : MvPolynomial.eval v H2 = 0 := by
    simpa using hvS H2 hH2mem
  have hH3eval : MvPolynomial.eval v H3 = 0 := by
    simpa using hvS H3 hH3mem
  have hXeval : MvPolynomial.eval v (MvPolynomial.X j) = 0 := by
    simpa using hvS (MvPolynomial.X j) hXmem
  have hFeval : MvPolynomial.eval v F = 0 := by
    simpa using hvS F hFmem
  have hFdeg : F.totalDegree ≤ 3 := by
    by_cases hFzero : F = 0
    · simp [hFzero]
    · rw [MvPolynomial.IsHomogeneous.totalDegree hF hFzero]
  have hTdeg : T.totalDegree ≤ 3 := by
    exact (MvPolynomial.totalDegree_taylor_le p F).trans hFdeg
  have hsum :
      (∑ i ∈ Finset.range (T.totalDegree + 1), MvPolynomial.homogeneousComponent i T) =
        ∑ i ∈ Finset.range 4, MvPolynomial.homogeneousComponent i T := by
    apply Finset.sum_subset
    · intro i hi
      apply Finset.mem_range.mpr
      have hi' : i < T.totalDegree + 1 := Finset.mem_range.mp hi
      omega
    · intro i hi hnot
      have hi4 : i < 4 := Finset.mem_range.mp hi
      have hge : T.totalDegree + 1 ≤ i := by
        have hn : ¬ i < T.totalDegree + 1 := by
          simpa only [Finset.mem_range] using hnot
        omega
      apply MvPolynomial.homogeneousComponent_eq_zero
      omega
  have hdecomp :
      (∑ i ∈ Finset.range 4, MvPolynomial.homogeneousComponent i T) = T := by
    calc
      _ = ∑ i ∈ Finset.range (T.totalDegree + 1), MvPolynomial.homogeneousComponent i T := hsum.symm
      _ = T := MvPolynomial.sum_homogeneousComponent T
  have hH1scaled (c : ℂ) : MvPolynomial.eval (c • v) H1 = 0 := by
    rw [MvPolynomial.IsHomogeneous.eval_smul hH1hom c v, hH1eval]
    simp
  have hH2scaled (c : ℂ) : MvPolynomial.eval (c • v) H2 = 0 := by
    rw [MvPolynomial.IsHomogeneous.eval_smul hH2hom c v, hH2eval]
    simp
  have hH3scaled (c : ℂ) : MvPolynomial.eval (c • v) H3 = 0 := by
    rw [MvPolynomial.IsHomogeneous.eval_smul hH3hom c v, hH3eval]
    simp
  have hH0scaled (c : ℂ) :
      MvPolynomial.eval (c • v) (MvPolynomial.homogeneousComponent 0 T) = 0 := by
    simp [MvPolynomial.homogeneousComponent_zero, ← MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_taylor, hpF, T]
  have hT_eval (c : ℂ) : MvPolynomial.eval (c • v) T = 0 := by
    rw [← hdecomp]
    rw [map_sum, Finset.sum_eq_zero]
    intro i hi
    have hi' : i < 4 := Finset.mem_range.mp hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with h | h | h | h
    · subst i
      exact hH0scaled c
    · subst i
      exact hH1scaled c
    · subst i
      exact hH2scaled c
    · subst i
      exact hH3scaled c
  have hline (c : ℂ) : MvPolynomial.eval (p + c • v) F = 0 := by
    simpa [T, MvPolynomial.eval_taylor, add_comm] using hT_eval c
  have hFscaled (c : ℂ) : MvPolynomial.eval (c • v) F = 0 := by
    rw [MvPolynomial.IsHomogeneous.eval_smul hF c v, hFeval]
    simp
  refine ⟨v, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hvj : v j = 0 := by simpa using hXeval
    have hmul : c * p j = 0 := by
      calc
        c * p j = (c • p) j := by simp
        _ = v j := (congrFun hc j).symm
        _ = 0 := hvj
    have hc0 : c = 0 := (mul_eq_zero.mp hmul).resolve_right hpj
    apply hv
    simpa [hc0] using hc
  · intro a b
    by_cases ha : a = 0
    · subst a
      simpa using hFscaled b
    · have hvec : a • p + b • v = a • (p + (b / a) • v) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [ha]
      rw [hvec, MvPolynomial.IsHomogeneous.eval_smul hF a (p + (b / a) • v)]
      simp [hline (b / a)]

end HodgeAtoms
