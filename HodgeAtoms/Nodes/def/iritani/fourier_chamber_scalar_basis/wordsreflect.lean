module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.levels
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.shift
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.normal
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.levelchar
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.wordweight
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.wordshift
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.wordsum
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.wordlevel
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.reindexshift.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.actionsum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Reflection half of the chamber words theorem: if `φ` of an element of
`G w` vanishes off level `k`, the element lies in level `k`, by reducing its
generating words to single-shift words, applying the level theorem for the
scalar basis to the total coefficients, and putting each grouped word in
level `k`. -/
theorem fourierChamberWords_reflect
    {F : Type} [TopologicalSpace F] {K : ℕ} {L J V : Type} [AddCommGroup L] [LinearOrder J]
    [AddCommGroup V] [Module ℂ V] (C Q : AddSubmonoid L) (s q : L)
    (hQ : Q ≤ C) (hs : s ∈ C) (hq : q ∈ C) (hy : s + q ∈ Q)
    (hC : ∀ l ∈ C, ∃ d ∈ Q, ∃ i j : ℕ, l = d + (i • s + j • q))
    (g : L →+ ℤ) (hgQ : ∀ d ∈ Q, g d = 0) (hgs : g s = 1) (hgq : g q = -1)
    (e : L →+ ℝ) (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    (weight : L →+ ℤ) (theta : J → ℤ)
    (beta : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing F ℂ)) (deg : Fin K → ℕ)
    (hbeta : ∀ i n, n ≠ deg i → (beta i) n = 0)
    (a : ∀ i, fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
      (fun l => weight l.1) theta ((deg i : ℤ)))
    (ha0 : ∀ i, (a i).val (0, 0) 0 = Polynomial.C (beta i))
    (G : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (G w))
    (φ : ∀ w, (G w) →ₗ[ℂ] fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
      (fun l => weight l.1) theta w)
    (word : ℕ → ℕ → (Fin K → L → (J →₀ ℕ) → Polynomial ℂ) → V)
    (hadd : ∀ (w : ℤ) (i j : ℕ) (c c' : Fin K → L → (J →₀ ℕ) → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) →
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c' t)) →
      word i j (c + c') = word i j c + word i j c')
    (hshift : ∀ (w : ℤ) (i j : ℕ) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) →
      word (i + 1) (j + 1) c = word i j (fun t l m => c t (l - (s + q)) m))
    (hword : ∀ (w w' : ℤ) (i j : ℕ) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) →
      w' = w + weight (i • s + j • q) →
      ∃ hv : word i j c ∈ G w', (∀ k ≤ i + j, (⟨word i j c, hv⟩ : G w') ∈ levels w' k) ∧
        ∀ value : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ),
          (∀ t, ∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            FourierCoefficientReindex (fun l : L => ((l + (i • s + j • q), (0 : ℤ)) : L × ℤ))
              (c t) scalar ∧
            FourierChamberScalarAction (H := OrdinaryCohomologyRing F ℂ) theta scalar
              (a t).val (value t)) →
          (φ w' ⟨word i j c, hv⟩).val = ∑ t, value t)
    (hlevel : ∀ w k, ∀ v ∈ levels w k, ∀ (l : L) (m : J →₀ ℕ),
      (∀ i j : ℕ, k ≤ i + j → l - (i • s + j • q) ∉ C) → (φ w v).val (l, 0) m = 0)
    (hgen : ∀ (w : ℤ) (k : ℕ) (v : G w),
      ∃ c : ℕ → ℕ → Fin K → L → (J →₀ ℕ) → Polynomial ℂ,
        (∀ i j t, FourierChamberScalarWeight (Q : Set L) weight theta
          (w - weight (i • s + j • q) - deg t) (c i j t)) ∧
        ∃ hv : ∑ n ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal n, word p.1 p.2 (c p.1 p.2) ∈ G w,
          v - ⟨_, hv⟩ ∈ levels w k)
    (w : ℤ) (k : ℕ) :
    ∀ v : G w, (∀ (l : L) (m : J →₀ ℕ), (∀ i j : ℕ, k ≤ i + j → l - (i • s + j • q) ∉ C) →
      (φ w v).val (l, 0) m = 0) → v ∈ levels w k := by
  intro v hvφ
  obtain ⟨gen, hgenw, hsumgen, hvgen⟩ := hgen w k v
  classical
  set Lev : Set L := {l | ∃ i j : ℕ, k ≤ i + j ∧ l - (i • s + j • q) ∈ C} with hLevdef
  set T : Finset ℤ := Finset.Ico (-(k : ℤ) + 1) (k : ℤ) with hTdef
  set S : Finset (ℕ × ℕ) :=
    (Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 < k) with hSdef
  set red : ℕ × ℕ → Fin K → L → (J →₀ ℕ) → Polynomial ℂ :=
    fun p t l mm => gen p.1 p.2 t (l - (min p.1 p.2) • (s + q)) mm with hreddef
  set Cn : ℤ → Fin K → L → (J →₀ ℕ) → Polynomial ℂ :=
    fun n => ∑ p ∈ S.filter (fun p => ((p.1 : ℤ) - (p.2 : ℤ)) = n), red p with hCndef
  set D : Fin K → L → (J →₀ ℕ) → Polynomial ℂ :=
    fun t l mm => ∑ n ∈ T, Cn n t (l - (n.toNat • s + (-n).toNat • q)) mm with hDdef
  have hout : ∀ l, (∀ i j : ℕ, k ≤ i + j → l - (i • s + j • q) ∉ C) ↔ l ∉ Lev := by
    intro l
    constructor
    · intro h hmem
      obtain ⟨i, j, hij, hm⟩ := hmem
      exact h i j hij hm
    · intro h i j hij hm
      exact h ⟨i, j, hij, hm⟩
  have ha_supp : ∀ t x m, x.2 ≠ 0 ∨ x.1 ∉ C → (a t).val x m = 0 := by
    intro t x m hx
    obtain ⟨l, kk⟩ := x
    apply ((mem_fourierTargetPositivePiece_iff).mp (a t).property).1 (l, kk) m
    rcases hx with hk | hl
    · exact Or.inl (fun hallowed => hk hallowed.2)
    · exact Or.inl (fun hallowed => hl hallowed.1)
  have hred_weight : ∀ p : ℕ × ℕ, p.1 + p.2 < k → ∀ t,
      FourierChamberScalarWeight (Q : Set L) weight theta
        (w - weight (((p.1 : ℤ) - (p.2 : ℤ)).toNat • s +
          (-((p.1 : ℤ) - (p.2 : ℤ))).toNat • q) - deg t) (red p t) := by
    intro p hp t
    have htr := fourierChamberScalarWeight_translateSub (hgenw p.1 p.2 t)
      (Q.nsmul_mem hy (min p.1 p.2))
    have hwshift : weight (((p.1 : ℤ) - (p.2 : ℤ)).toNat • s +
          (-((p.1 : ℤ) - (p.2 : ℤ))).toNat • q) =
        weight (p.1 • s + p.2 • q) - ((min p.1 p.2 : ℕ) : ℤ) * weight (s + q) := by
      have h1 : (min p.1 p.2) • s + (p.1 - min p.1 p.2) • s = p.1 • s := by
        rw [← add_nsmul, Nat.add_sub_cancel' (min_le_left p.1 p.2)]
      have h2 : (min p.1 p.2) • q + (p.2 - min p.1 p.2) • q = p.2 • q := by
        rw [← add_nsmul, Nat.add_sub_cancel' (min_le_right p.1 p.2)]
      have harg : p.1 • s + p.2 • q =
          (min p.1 p.2) • (s + q) +
            ((p.1 - min p.1 p.2) • s + (p.2 - min p.1 p.2) • q) := by
        rw [nsmul_add]
        rw [show (min p.1 p.2) • s + (min p.1 p.2) • q +
            ((p.1 - min p.1 p.2) • s + (p.2 - min p.1 p.2) • q) =
          ((min p.1 p.2) • s + (p.1 - min p.1 p.2) • s) +
            ((min p.1 p.2) • q + (p.2 - min p.1 p.2) • q) by abel, h1, h2]
      rw [fourierChamberShift_int_sub_nat, harg]
      simp only [map_add, map_nsmul, nsmul_eq_mul,
        Nat.cast_sub (min_le_left p.1 p.2), Nat.cast_sub (min_le_right p.1 p.2)]
      ring
    rw [hwshift]
    simp only [map_nsmul, nsmul_eq_mul] at htr
    rwa [show (w - weight (p.1 • s + p.2 • q) - (deg t : ℤ)) +
        ((min p.1 p.2 : ℕ) : ℤ) * weight (s + q) =
      w - (weight (p.1 • s + p.2 • q) - ((min p.1 p.2 : ℕ) : ℤ) * weight (s + q)) -
        (deg t : ℤ) by ring] at htr
  have hCn_weight : ∀ n t, FourierChamberScalarWeight (Q : Set L) weight theta
      (w - weight (n.toNat • s + (-n).toNat • q) - deg t) (Cn n t) := by
    intro n t
    have hsum := fourierChamberScalarWeight_wordSum
      (s := S.filter (fun p => ((p.1 : ℤ) - (p.2 : ℤ)) = n))
      (f := fun p => red p t) (by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hpS : p.1 + p.2 < k := by
          have hp' := hp.1
          rw [hSdef, Finset.mem_filter] at hp'
          exact hp'.2
        have h := hred_weight p hpS t
        rwa [hp.2] at h)
    rw [hCndef]
    simp only [Finset.sum_apply]
    exact hsum
  have hCn_suppQ : ∀ n t d mm, Cn n t d mm ≠ 0 → d ∈ Q := by
    intro n t d mm hne
    by_contra hdnot
    apply hne
    simp only [hCndef, hreddef, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro p _
    apply ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hgenw p.1 p.2 t)).1
    left
    intro heQcoe
    apply hdnot
    have heQ : d - (min p.1 p.2) • (s + q) ∈ Q := SetLike.mem_coe.mp heQcoe
    have heq : d = (d - (min p.1 p.2) • (s + q)) + (min p.1 p.2) • (s + q) := by abel
    rw [heq]
    exact add_mem heQ (Q.nsmul_mem hy _)
  have hCn_suppC : ∀ n t d mm, Cn n t d mm ≠ 0 →
      d + (n.toNat • s + (-n).toNat • q) ∈ C :=
    fun n t d mm hne =>
      add_mem (hQ (hCn_suppQ n t d mm hne)) (fourierChamberShift_mem hs hq n)
  have hS_mem : ∀ p ∈ S, p.1 + p.2 < k ∧ p.1 < k ∧ p.2 < k := by
    intro p hp
    rw [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_range] at hp
    exact ⟨hp.2, hp.1.1, hp.1.2⟩
  have hmapsS_T : ∀ p ∈ S, ((p.1 : ℤ) - (p.2 : ℤ)) ∈ T := by
    intro p hp
    have hsum := (hS_mem p hp).1
    rw [hTdef, Finset.mem_Ico]
    constructor <;> omega
  have hsum_eq : (∑ n ∈ T, word n.toNat (-n).toNat (Cn n)) =
      ∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn, word p.1 p.2 (gen p.1 p.2) := by
    have step1 : (∑ n ∈ T, word n.toNat (-n).toNat (Cn n)) =
        ∑ n ∈ T, ∑ p ∈ S.filter (fun p => ((p.1 : ℤ) - (p.2 : ℤ)) = n),
          word n.toNat (-n).toNat (red p) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [hCndef]
      exact fourierChamberWords_word_sum hadd (w - weight (n.toNat • s + (-n).toNat • q))
        n.toNat (-n).toNat (by
          intro p hp t
          rw [Finset.mem_filter] at hp
          have h := hred_weight p (hS_mem p hp.1).1 t
          rwa [hp.2] at h)
    have step2 : (∑ n ∈ T, ∑ p ∈ S.filter (fun p => ((p.1 : ℤ) - (p.2 : ℤ)) = n),
          word n.toNat (-n).toNat (red p)) =
        ∑ p ∈ S, word ((p.1 : ℤ) - (p.2 : ℤ)).toNat (-((p.1 : ℤ) - (p.2 : ℤ))).toNat
          (red p) := by
      have step2a : (∑ n ∈ T, ∑ p ∈ S.filter (fun p => ((p.1 : ℤ) - (p.2 : ℤ)) = n),
            word n.toNat (-n).toNat (red p)) =
          ∑ n ∈ T, ∑ p ∈ S.filter (fun p => ((p.1 : ℤ) - (p.2 : ℤ)) = n),
            word ((p.1 : ℤ) - (p.2 : ℤ)).toNat (-((p.1 : ℤ) - (p.2 : ℤ))).toNat (red p) :=
        Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun p hp => by
          rw [Finset.mem_filter] at hp
          rw [hp.2]))
      exact step2a.trans (Finset.sum_fiberwise_of_maps_to hmapsS_T
        (fun p => word ((p.1 : ℤ) - (p.2 : ℤ)).toNat
          (-((p.1 : ℤ) - (p.2 : ℤ))).toNat (red p)))
    have step3 : (∑ p ∈ S, word ((p.1 : ℤ) - (p.2 : ℤ)).toNat
          (-((p.1 : ℤ) - (p.2 : ℤ))).toNat (red p)) =
        ∑ p ∈ S, word p.1 p.2 (gen p.1 p.2) := by
      apply Finset.sum_congr rfl
      intro p _
      have h1 : ((p.1 : ℤ) - (p.2 : ℤ)).toNat = p.1 - min p.1 p.2 := by omega
      have h2 : (-((p.1 : ℤ) - (p.2 : ℤ))).toNat = p.2 - min p.1 p.2 := by omega
      rw [h1, h2]
      exact (fourierChamberWords_word_reduce hy hshift p.1 p.2
        (w - weight (p.1 • s + p.2 • q)) (gen p.1 p.2)
        (fun t => hgenw p.1 p.2 t)).symm
    have step4 : (∑ p ∈ S, word p.1 p.2 (gen p.1 p.2)) =
        ∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn, word p.1 p.2 (gen p.1 p.2) := by
      have hfiber : ∀ nn ∈ Finset.range k,
          S.filter (fun p => p.1 + p.2 = nn) = Finset.antidiagonal nn := by
        intro nn hn
        rw [Finset.mem_range] at hn
        ext p
        simp only [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_antidiagonal]
        omega
      calc (∑ p ∈ S, word p.1 p.2 (gen p.1 p.2))
          = ∑ nn ∈ Finset.range k, ∑ p ∈ S.filter (fun p => p.1 + p.2 = nn),
              word p.1 p.2 (gen p.1 p.2) :=
            (Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range k)
              (g := fun p : ℕ × ℕ => p.1 + p.2)
              (by
                intro p hp
                rw [Finset.mem_range]
                exact (hS_mem p hp).1)
              (fun p => word p.1 p.2 (gen p.1 p.2))).symm
        _ = ∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
              word p.1 p.2 (gen p.1 p.2) :=
            Finset.sum_congr rfl (fun nn hn => by rw [hfiber nn hn])
    exact step1.trans (step2.trans (step3.trans step4))
  have hscalar_ex : ∀ n t, ∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : L => ((l + (n.toNat • s + (-n).toNat • q), (0 : ℤ)) : L × ℤ))
        (Cn n t) scalar ∧
      ∀ x m, scalar x m =
        if x.2 = 0 then Cn n t (x.1 - (n.toNat • s + (-n).toNat • q)) m else 0 :=
    fun n t => fourierCoefficientReindex_exists_shift _ _
  choose scalar_n hscalar_n_re hscalar_n_form using hscalar_ex
  have hscalar_n0 : ∀ n t l m, scalar_n n t (l, 0) m =
      Cn n t (l - (n.toNat • s + (-n).toNat • q)) m := by
    intro n t l m
    rw [hscalar_n_form n t (l, 0) m]
    simp
  have hscalar_nK : ∀ n t l kk m, kk ≠ 0 → scalar_n n t (l, kk) m = 0 := by
    intro n t l kk m hk
    rw [hscalar_n_form n t (l, kk) m]
    simp [hk]
  have hs_n : ∀ n t x m, x.2 ≠ 0 ∨ x.1 ∉ C → scalar_n n t x m = 0 := by
    intro n t x m hx
    obtain ⟨l, kk⟩ := x
    by_cases hk0 : kk = 0
    · subst hk0
      rcases hx with hk | hl
      · exact absurd rfl hk
      · rw [hscalar_n0]
        by_cases hne : Cn n t (l - (n.toNat • s + (-n).toNat • q)) m = 0
        · exact hne
        · exfalso
          have hmem := hCn_suppC n t (l - (n.toNat • s + (-n).toNat • q)) m hne
          rw [sub_add_cancel] at hmem
          exact hl hmem
    · exact hscalar_nK n t l kk m hk0
  have hvalue_ex : ∀ n t, ∃ v : (L × ℤ) → (J →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing F ℂ),
      FourierChamberScalarAction theta (scalar_n n t) (a t).val v ∧
      (∀ l kk m, kk ≠ 0 → v (l, kk) m = 0) ∧
      ∀ l m, v (l, 0) m =
        ∑ p ∈ fourierChamberScalarBasisParts C e hfin l m,
          (if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkKoszulSign theta
                (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              (Polynomial.map (algebraMap ℂ _) (scalar_n n t (p.1, 0) p.2.1) * (a t).val (l - p.1, 0) p.2.2)
            else 0) :=
    fun n t => fourierChamberScalarBasis_action_exists he hfin (hs_n n t) (ha_supp t)
  choose value_n hvalue_n_act hvalue_nK hvalue_n_exp using hvalue_ex
  have hex_n : ∀ n, ∃ hv : word n.toNat (-n).toNat (Cn n) ∈ G w,
      (φ w ⟨word n.toNat (-n).toNat (Cn n), hv⟩).val = ∑ t, value_n n t := by
    intro n
    obtain ⟨hv, -, hφ⟩ := hword (w - weight (n.toNat • s + (-n).toNat • q)) w
      n.toNat (-n).toNat (Cn n) (fun t => hCn_weight n t) (by ring)
    exact ⟨hv, hφ (value_n n)
      (fun t => ⟨scalar_n n t, hscalar_n_re n t, hvalue_n_act n t⟩)⟩
  choose hv_n hφ_n using hex_n
  have hsubtype : (⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
        word p.1 p.2 (gen p.1 p.2), hsumgen⟩ : G w) =
      ∑ n ∈ T, ⟨word n.toNat (-n).toNat (Cn n), hv_n n⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum]
    exact hsum_eq.symm
  have hφsum : ∀ l m, (φ w ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
        word p.1 p.2 (gen p.1 p.2), hsumgen⟩).val (l, 0) m =
      ∑ n ∈ T, ∑ t, value_n n t (l, 0) m := by
    intro l m
    calc (φ w ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
          word p.1 p.2 (gen p.1 p.2), hsumgen⟩).val (l, 0) m
        = ∑ n ∈ T, (φ w ⟨word n.toNat (-n).toNat (Cn n), hv_n n⟩).val (l, 0) m := by
          rw [hsubtype]
          simp only [map_sum, Submodule.coe_sum, Finset.sum_apply]
      _ = ∑ n ∈ T, ∑ t, value_n n t (l, 0) m :=
          Finset.sum_congr rfl (fun n _ => by
            simp only [hφ_n n, Finset.sum_apply])
  have hcscalar_ex : ∀ t, ∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : L => ((l, (0 : ℤ)) : L × ℤ)) (D t) scalar ∧
      (∀ l m, scalar (l, 0) m = D t l m) ∧
      ∀ l kk m, kk ≠ 0 → scalar (l, kk) m = 0 :=
    fun t => fourierCoefficientReindex_exists_inclusion _
  choose scalar_D hscalar_D_re hscalar_D0 hscalar_DK using hcscalar_ex
  have hs_D : ∀ t x m, x.2 ≠ 0 ∨ x.1 ∉ C → scalar_D t x m = 0 := by
    intro t x m hx
    obtain ⟨l, kk⟩ := x
    by_cases hk0 : kk = 0
    · subst hk0
      rcases hx with hk | hl
      · exact absurd rfl hk
      · rw [hscalar_D0]
        simp only [hDdef]
        apply Finset.sum_eq_zero
        intro n _
        by_cases hne : Cn n t (l - (n.toNat • s + (-n).toNat • q)) m = 0
        · exact hne
        · exfalso
          have hmem := hCn_suppC n t (l - (n.toNat • s + (-n).toNat • q)) m hne
          rw [sub_add_cancel] at hmem
          exact hl hmem
    · exact hscalar_DK t l kk m hk0
  have hc_D : ∀ t l m, (l ∉ C ∨ ∃ j, Odd (theta j) ∧ 1 < m j) → D t l m = 0 := by
    intro t l m hl
    simp only [hDdef]
    apply Finset.sum_eq_zero
    intro n _
    rcases hl with hlC | hodd
    · by_cases hne : Cn n t (l - (n.toNat • s + (-n).toNat • q)) m = 0
      · exact hne
      · exfalso
        have hmem := hCn_suppC n t (l - (n.toNat • s + (-n).toNat • q)) m hne
        rw [sub_add_cancel] at hmem
        exact hlC hmem
    · exact ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hCn_weight n t)).1
        (l - (n.toNat • s + (-n).toNat • q)) m (Or.inr hodd)
  have hvalueD_ex : ∀ t, ∃ v : (L × ℤ) → (J →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing F ℂ),
      FourierChamberScalarAction theta (scalar_D t) (a t).val v ∧
      (∀ l kk m, kk ≠ 0 → v (l, kk) m = 0) ∧
      ∀ l m, v (l, 0) m =
        ∑ p ∈ fourierChamberScalarBasisParts C e hfin l m,
          (if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkKoszulSign theta
                (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              (Polynomial.map (algebraMap ℂ _) (scalar_D t (p.1, 0) p.2.1) * (a t).val (l - p.1, 0) p.2.2)
            else 0) :=
    fun t => fourierChamberScalarBasis_action_exists he hfin (hs_D t) (ha_supp t)
  choose value_D hvalue_D_act hvalue_DK hvalue_D_exp using hvalueD_ex
  have hscalar_D_eq_sum : ∀ t x m, scalar_D t x m = ∑ n ∈ T, scalar_n n t x m := by
    intro t x m
    obtain ⟨l, kk⟩ := x
    by_cases hk : kk = 0
    · subst hk
      rw [hscalar_D0]
      simp only [hDdef]
      apply Finset.sum_congr rfl
      intro n _
      exact (hscalar_n0 n t l m).symm
    · rw [hscalar_DK t l kk m hk]
      exact (Finset.sum_eq_zero (fun n _ => hscalar_nK n t l kk m hk)).symm
  have hvalueD_sum : ∀ t l m, value_D t (l, 0) m =
      ∑ n ∈ T, value_n n t (l, 0) m := by
    intro t l m
    have hfun : scalar_D t = ∑ n ∈ T, scalar_n n t := by
      funext x mm
      rw [hscalar_D_eq_sum t x mm]
      simp only [Finset.sum_apply]
    have hactD_sum : FourierChamberScalarAction theta (∑ n ∈ T, scalar_n n t)
        (a t).val (value_D t) := by
      rw [← hfun]
      exact hvalue_D_act t
    exact fourierChamberScalarAction_sum_apply he hfin
      (fun n _ x mm hx => hs_n n t x mm hx) (ha_supp t)
      (fun n _ => hvalue_n_act n t) hactD_sum l m
  have hφsum0 : ∀ l m, l ∉ Lev →
      (φ w ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
        word p.1 p.2 (gen p.1 p.2), hsumgen⟩).val (l, 0) m = 0 := by
    intro l m hl
    have hout_l := (hout l).mpr hl
    have heqφ : (φ w v).val (l, 0) m =
        (φ w ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
          word p.1 p.2 (gen p.1 p.2), hsumgen⟩).val (l, 0) m +
        (φ w (v - ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
          word p.1 p.2 (gen p.1 p.2), hsumgen⟩)).val (l, 0) m := by
      have hvv : v = ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
            word p.1 p.2 (gen p.1 p.2), hsumgen⟩ +
          (v - ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
            word p.1 p.2 (gen p.1 p.2), hsumgen⟩) := (add_sub_cancel _ _).symm
      calc (φ w v).val (l, 0) m =
            ((φ w ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
              word p.1 p.2 (gen p.1 p.2), hsumgen⟩ +
            φ w (v - ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
              word p.1 p.2 (gen p.1 p.2), hsumgen⟩)).val) (l, 0) m := by
            nth_rewrite 1 [hvv]; rw [map_add]
        _ = (φ w ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
              word p.1 p.2 (gen p.1 p.2), hsumgen⟩).val (l, 0) m +
            (φ w (v - ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
              word p.1 p.2 (gen p.1 p.2), hsumgen⟩)).val (l, 0) m := rfl
    have h1 := hvφ l m hout_l
    have h2 := hlevel w k _ hvgen l m hout_l
    rw [h1, h2, add_zero] at heqφ
    exact heqφ.symm
  have hsumD0 : ∀ l m, l ∉ Lev → ∑ t, value_D t (l, 0) m = 0 := by
    intro l m hl
    have h1 : (∑ t, value_D t (l, 0) m) =
        ∑ n ∈ T, ∑ t, value_n n t (l, 0) m := by
      calc (∑ t, value_D t (l, 0) m)
          = ∑ t, ∑ n ∈ T, value_n n t (l, 0) m :=
            Finset.sum_congr rfl (fun t _ => hvalueD_sum t l m)
        _ = ∑ n ∈ T, ∑ t, value_n n t (l, 0) m := Finset.sum_comm
    rw [h1, ← hφsum l m]
    exact hφsum0 l m hl
  have ha_of_level : ∀ t (l : L × ℤ) m, ¬ (l.1 ∈ C ∧ l.2 = 0) → (a t).val l m = 0 :=
    fun t l m h =>
      ((mem_fourierTargetPositivePiece_iff).mp (a t).property).1 l m (Or.inl h)
  have haodd : ∀ t (l : L × ℤ) m, (∃ j, Odd (theta j) ∧ 1 < m j) → (a t).val l m = 0 :=
    fun t l m h =>
      ((mem_fourierTargetPositivePiece_iff).mp (a t).property).1 l m (Or.inr h)
  have hD0 := fourierChamberScalarBasis_eq_zero_of_level he hfin Lev
    (fun l hl a' ha' => fourierChamberWords_level_add_mem hl ha') beta
    (fun t => (a t).val) ha_of_level haodd ha0 D hc_D scalar_D
    (fun t => hscalar_D_re t) value_D (fun t => hvalue_D_act t) hsumD0
  have hCnLev : ∀ n ∈ T, ∀ t d mm, Cn n t d mm ≠ 0 →
      d + (n.toNat • s + (-n).toNat • q) ∈ Lev := by
    intro n hn t d mm hne
    by_contra hnot
    have hDrel := hD0 t (d + (n.toNat • s + (-n).toNat • q)) mm hnot
    have hsum_single : (∑ n' ∈ T,
          Cn n' t ((d + (n.toNat • s + (-n).toNat • q)) -
            (n'.toNat • s + (-n').toNat • q)) mm) =
          Cn n t ((d + (n.toNat • s + (-n).toNat • q)) -
            (n.toNat • s + (-n).toNat • q)) mm := by
      apply Finset.sum_eq_single n
      · intro n' _ hnne
        by_cases hterm0 : Cn n' t ((d + (n.toNat • s + (-n).toNat • q)) -
            (n'.toNat • s + (-n').toNat • q)) mm = 0
        · exact hterm0
        · exfalso
          have heQ := hCn_suppQ n' t ((d + (n.toNat • s + (-n).toNat • q)) -
            (n'.toNat • s + (-n').toNat • q)) mm hterm0
          have hdQ := hCn_suppQ n t d mm hne
          have hg1 := hgQ _ heQ
          rw [map_sub, map_add, hgQ d hdQ, fourierChamberShift_g hgs hgq n,
            fourierChamberShift_g hgs hgq n'] at hg1
          exact hnne (by omega)
      · intro hnnot
        exact absurd hn hnnot
    simp only [hDdef] at hDrel
    rw [hsum_single] at hDrel
    rw [add_sub_cancel_right] at hDrel
    exact hne hDrel
  have hwordLev : ∀ (w w' : ℤ) (i j : ℕ) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) →
      w' = w + weight (i • s + j • q) →
      ∃ hv : word i j c ∈ G w', ∀ k ≤ i + j, (⟨word i j c, hv⟩ : G w') ∈ levels w' k := by
    intro w' w'' i j c hw hw'
    obtain ⟨hv, hlev, -⟩ := hword w' w'' i j c hw hw'
    exact ⟨hv, hlev⟩
  have hlev_n : ∀ n ∈ T, (⟨word n.toNat (-n).toNat (Cn n), hv_n n⟩ : G w) ∈
      levels w k := by
    intro n hn
    obtain ⟨hv4, hlev4⟩ := fourierChamberWords_word_mem_level hQ hy hC hgQ hgs hgq
      hshift hwordLev (W := w - weight (n.toNat • s + (-n).toNat • q)) (k := k)
      (n := n) (c := Cn n) (fun t => hCn_weight n t)
      (fun t d mm hne => hCnLev n hn t d mm hne)
    have hgen : ∀ (a : ℤ), a = w →
        ∀ hv : word n.toNat (-n).toNat (Cn n) ∈ G a,
        (⟨word n.toNat (-n).toNat (Cn n), hv⟩ : G a) ∈ levels a k →
        (⟨word n.toNat (-n).toNat (Cn n), hv_n n⟩ : G w) ∈ levels w k := by
      intro a ha hv hlev
      subst ha
      exact hlev
    exact hgen _ (sub_add_cancel w _) hv4 hlev4
  have hsumlev : (⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
        word p.1 p.2 (gen p.1 p.2), hsumgen⟩ : G w) ∈ levels w k := by
    rw [hsubtype]
    exact sum_mem (fun n hn => hlev_n n hn)
  have hv_eq : v = ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
        word p.1 p.2 (gen p.1 p.2), hsumgen⟩ +
      (v - ⟨∑ nn ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal nn,
        word p.1 p.2 (gen p.1 p.2), hsumgen⟩) := (add_sub_cancel _ _).symm
  rw [hv_eq]
  exact add_mem hsumlev hvgen

end HodgeAtoms
