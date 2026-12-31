module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.shift
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.levelchar
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.wordshift
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.wordweight
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- A word whose scalar tuple is supported on exponents whose shift by `n`
lies in level `k` itself lies in level `k`: rewriting it with `j₀` extra
pairs of shifts, for the least `j₀` with `|n| + 2j₀ ≥ k`, puts it in level
`k` by the word level hypothesis. -/
theorem fourierChamberWords_word_mem_level {K : ℕ} {L J V : Type} [AddCommGroup L]
    [LinearOrder J] [AddCommGroup V] [Module ℂ V]
    {Q C : AddSubmonoid L} {s q : L} (hQ : Q ≤ C) (hy : s + q ∈ Q)
    (hC : ∀ l ∈ C, ∃ d ∈ Q, ∃ i j : ℕ, l = d + (i • s + j • q))
    {g : L →+ ℤ} (hgQ : ∀ d ∈ Q, g d = 0) (hgs : g s = 1) (hgq : g q = -1)
    {weight : L →+ ℤ} {theta : J → ℤ} {deg : Fin K → ℕ}
    {G : ℤ → Submodule ℂ V} {levels : ∀ w, ℕ → Submodule ℂ (G w)}
    {word : ℕ → ℕ → (Fin K → L → (J →₀ ℕ) → Polynomial ℂ) → V}
    (hshift : ∀ (w : ℤ) (i j : ℕ) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) →
      word (i + 1) (j + 1) c = word i j (fun t l m => c t (l - (s + q)) m))
    (hwordLev : ∀ (w w' : ℤ) (i j : ℕ) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) →
      w' = w + weight (i • s + j • q) →
      ∃ hv : word i j c ∈ G w', ∀ k ≤ i + j, (⟨word i j c, hv⟩ : G w') ∈ levels w' k)
    {W : ℤ} {k : ℕ} {n : ℤ} {c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ}
    (hc : ∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (W - deg t) (c t))
    (hsupp : ∀ t d mm, c t d mm ≠ 0 →
      d + (n.toNat • s + (-n).toNat • q) ∈
        {l | ∃ i j : ℕ, k ≤ i + j ∧ l - (i • s + j • q) ∈ C}) :
    ∃ hv : word n.toNat (-n).toNat c ∈ G (W + weight (n.toNat • s + (-n).toNat • q)),
      (⟨word n.toNat (-n).toNat c, hv⟩ :
        G (W + weight (n.toNat • s + (-n).toNat • q))) ∈
        levels (W + weight (n.toNat • s + (-n).toNat • q)) k := by
  obtain ⟨j0, hj0ineq, hj0unif⟩ :=
    fourierChamberWords_level_uniform hQ hy hC hgQ hgs hgq k n
  have hweight_c' : ∀ t, FourierChamberScalarWeight (Q : Set L) weight theta
      ((W - (j0 : ℤ) * weight (s + q)) - deg t)
      ((fun t l mm => c t (l + j0 • (s + q)) mm) t) := by
    intro t
    have hsuppQ : ∀ l mm, c t (l + j0 • (s + q)) mm ≠ 0 → l ∈ (Q : Set L) := by
      intro l mm hne
      have hdQ : l + j0 • (s + q) ∈ Q := by
        by_contra hdnot
        apply hne
        exact ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hc t)).1
          (l + j0 • (s + q)) mm
          (Or.inl (fun h => hdnot (SetLike.mem_coe.mp h)))
      have hLev := hsupp t (l + j0 • (s + q)) mm hne
      have hmem := hj0unif (l + j0 • (s + q)) hdQ hLev
      rw [add_sub_cancel_right] at hmem
      exact SetLike.mem_coe.mpr hmem
    have htr := fourierChamberScalarWeight_translateAdd (a := j0 • (s + q)) (hc t) hsuppQ
    have hwj : weight (j0 • (s + q)) = (j0 : ℤ) * weight (s + q) := by
      rw [map_nsmul]
      exact nsmul_eq_mul _ _
    rw [hwj] at htr
    rw [show (W - (j0 : ℤ) * weight (s + q)) - (deg t : ℤ) =
      (W - (deg t : ℤ)) - (j0 : ℤ) * weight (s + q) by ring]
    exact htr
  have hw'eq : W + weight (n.toNat • s + (-n).toNat • q) =
      (W - (j0 : ℤ) * weight (s + q)) +
        weight ((n.toNat + j0) • s + ((-n).toNat + j0) • q) := by
    have harg : (n.toNat + j0) • s + ((-n).toNat + j0) • q =
        (n.toNat • s + (-n).toNat • q) + j0 • (s + q) := by
      rw [add_nsmul, add_nsmul, nsmul_add]; abel
    rw [harg]
    simp only [map_add, map_nsmul, nsmul_eq_mul]
    ring
  obtain ⟨hv_big, hlev_big⟩ := hwordLev (W - (j0 : ℤ) * weight (s + q))
    (W + weight (n.toNat • s + (-n).toNat • q)) (n.toNat + j0) ((-n).toNat + j0)
    (fun t l mm => c t (l + j0 • (s + q)) mm) hweight_c' hw'eq
  have hkle : k ≤ (n.toNat + j0) + ((-n).toNat + j0) := by
    have h := Int.toNat_add_toNat_neg_eq_natAbs n
    omega
  have hlevk := hlev_big k hkle
  have heq : word (n.toNat + j0) ((-n).toNat + j0)
        (fun t l mm => c t (l + j0 • (s + q)) mm) =
      word n.toNat (-n).toNat c := by
    rw [fourierChamberWords_word_add_add hy hshift j0 n.toNat (-n).toNat
      (W - (j0 : ℤ) * weight (s + q)) _ hweight_c']
    congr 1
    funext t l mm
    show c t ((l - j0 • (s + q)) + j0 • (s + q)) mm = c t l mm
    rw [sub_add_cancel]
  have hv_small : word n.toNat (-n).toNat c ∈
      G (W + weight (n.toNat • s + (-n).toNat • q)) := by
    rw [← heq]; exact hv_big
  refine ⟨hv_small, ?_⟩
  have hsub : (⟨word n.toNat (-n).toNat c, hv_small⟩ :
        G (W + weight (n.toNat • s + (-n).toNat • q))) =
      ⟨word (n.toNat + j0) ((-n).toNat + j0)
        (fun t l mm => c t (l + j0 • (s + q)) mm), hv_big⟩ :=
    Subtype.ext heq.symm
  rw [hsub]
  exact hlevk

end HodgeAtoms
