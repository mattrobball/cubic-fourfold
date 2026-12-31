module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.levels
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.finiteness
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.action_add
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.reindex_mul
import Mathlib.Algebra.BigOperators.Finprod

public section

namespace HodgeAtoms

/-- Projection formula for a chamber frame: if an element of the source expands in the
frame on the first target, its image on the second target expands in the transported
frame, given the approximation property. -/
@[blueprint "HodgeAtoms.fourierChamberFrame_projection_formula"]
theorem fourierChamberFrame_projection_formula
    {F F' : Type} [TopologicalSpace F] [TopologicalSpace F'] {K : ℕ} {L J : Type}
    [AddCommGroup L] [LinearOrder J] (C : AddSubmonoid L) (s q : L)
    (hs : s ∈ C) (hq : q ∈ C) (hs0 : s ≠ 0) (hq0 : q ≠ 0)
    (e : L →+ ℝ) (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    (weight : L →+ ℤ) (theta : J → ℤ)
    (beta : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing F ℂ)) (deg : Fin K → ℕ)
    (hbeta : ∀ i n, n ≠ deg i → (beta i) n = 0)
    (a : ∀ i, fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
      (fun l => weight l.1) theta ((deg i : ℤ)))
    (ha0 : ∀ i, (a i).val (0, 0) 0 = Polynomial.C (beta i))
    (E : AddSubmonoid L) (weight' : (L × ℤ) →+ ℤ) (lam : L →+ L × ℤ)
    (hlam : ∀ l, weight' (lam l) = weight l)
    (hE : ∀ (l : L) (B : ℤ), {d | d ∈ C ∧ weight d ≤ B ∧ l - (lam d).1 ∈ E}.Finite)
    (ρ : ℤ) (a' : ∀ i, fourierTargetPositivePiece F' L J (fun l => l.1 ∈ E) weight' theta
      ((deg i : ℤ) - ρ))
    {U : ℤ → Type} [∀ w, AddCommGroup (U w)] [∀ w, Module ℂ (U w)]
    (φ : ∀ w, U w →ₗ[ℂ] fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
      (fun l => weight l.1) theta w)
    (φ' : ∀ w, U w →ₗ[ℂ] fourierTargetPositivePiece F' L J (fun l => l.1 ∈ E) weight' theta (w - ρ))
    (happ : ∀ (w : ℤ) (x : U w) (l : L) (m : J →₀ ℕ) (k₀ : ℕ), ∃ k, k₀ ≤ k ∧
      ∃ (y : U w) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ)
        (value : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
        (value' : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ)),
        (∀ i, FourierChamberScalarWeight (C : Set L) weight theta (w - deg i) (c i) ∧
          (∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) (c i) scalar ∧
            FourierChamberScalarAction (H := OrdinaryCohomologyRing F ℂ) theta scalar
              (a i).val (value i)) ∧
          ∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            FourierCoefficientReindex (fun l : L => lam l) (c i) scalar ∧
            FourierChamberScalarAction (H := OrdinaryCohomologyRing F' ℂ) theta scalar
              (a' i).val (value' i)) ∧
        (φ w y).val = ∑ i, value i ∧ (φ' w y).val = ∑ i, value' i ∧
        (∀ (l' : L) (m' : J →₀ ℕ), (∀ i j : ℕ, k ≤ i + j → l' - (i • s + j • q) ∉ C) →
          (φ w x).val (l', 0) m' = (φ w y).val (l', 0) m') ∧
        ∀ κ : ℤ, (φ' w x).val (l, κ) m = (φ' w y).val (l, κ) m)
    (w : ℤ) (x : U w) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ)
    (value : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
    (value' : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ))
    (hc : ∀ i, FourierChamberScalarWeight (C : Set L) weight theta (w - deg i) (c i) ∧
      (∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
        FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) (c i) scalar ∧
        FourierChamberScalarAction (H := OrdinaryCohomologyRing F ℂ) theta scalar
          (a i).val (value i)) ∧
      ∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
        FourierCoefficientReindex (fun l : L => lam l) (c i) scalar ∧
        FourierChamberScalarAction (H := OrdinaryCohomologyRing F' ℂ) theta scalar
          (a' i).val (value' i))
    (hx : (φ w x).val = ∑ i, value i) :
    (φ' w x).val = ∑ i, value' i := by
  classical
  have hsub_act : ∀ {L J H : Type} [AddCommMonoid L] [LinearOrder J] [Ring H] [Algebra ℂ H]
      {theta : J → ℤ} {c₁ c₂ : L → (J →₀ ℕ) → Polynomial ℂ}
      {v out₁ out₂ : L → (J →₀ ℕ) → Polynomial H},
      FourierChamberScalarAction theta c₁ v out₁ →
      FourierChamberScalarAction theta c₂ v out₂ →
      FourierChamberScalarAction theta (c₁ - c₂) v (out₁ - out₂) := by
    intro L J H _ _ _ _ theta c₁ c₂ v out₁ out₂ h1 h2
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact fourierChamberScalarAction_add_scalar h1 (fourierChamberScalarAction_neg_scalar h2)
  have hc_iff : ∀ i, (∀ l m, (l ∉ C ∨ (∃ j, Odd (theta j) ∧ 1 < m j)) → c i l m = 0) ∧
      ∀ l m k, (c i l m).coeff k ≠ 0 →
        weight l + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (k : ℤ) = w - (deg i : ℤ) :=
    fun i => (fourierChamberScalarWeight_iff (C : Set L) weight theta (w - (deg i : ℤ))
      (c i)).mp (hc i).1
  have ha_iff : ∀ i, (∀ l m, (¬(l.1 ∈ C ∧ l.2 = 0) ∨ (∃ j, Odd (theta j) ∧ 1 < m j)) →
        (a i).val l m = 0) ∧
      (∀ l m, ∃ b : ℤ, ∀ k < b, (a i).val (l, k) m = 0) ∧
      ∀ l m k n, (((a i).val l m).coeff k) n ≠ 0 →
        weight l.1 + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (k : ℤ) + (n : ℤ) =
          (deg i : ℤ) :=
    fun i => (mem_fourierTargetPositivePiece_iff).mp (a i).property
  have ha'_iff : ∀ i, (∀ l m, (¬(l.1 ∈ E) ∨ (∃ j, Odd (theta j) ∧ 1 < m j)) →
        (a' i).val l m = 0) ∧
      (∀ l m, ∃ b : ℤ, ∀ k < b, (a' i).val (l, k) m = 0) ∧
      ∀ l m k n, (((a' i).val l m).coeff k) n ≠ 0 →
        weight' l + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (k : ℤ) + (n : ℤ) =
          (deg i : ℤ) - ρ :=
    fun i => (mem_fourierTargetPositivePiece_iff).mp (a' i).property
  choose sc hsc_re hsc_act using (fun i => (hc i).2.1)
  choose sc' hsc'_re hsc'_act using (fun i => (hc i).2.2)
  funext ⟨l, κ⟩ m
  rw [Finset.sum_apply, Finset.sum_apply]
  set T : ℤ := m.sum fun j e => (e : ℤ) * |theta j| with hTdef
  obtain ⟨k0, hk0⟩ := fourierChamberFrame_level_finiteness (J := J) hs hq hs0 hq0 he hE l (w + T)
  obtain ⟨k, hk0k, y, cfam, value2, value2', hc2, hφy, hφ'y, hagree_l, hagree_κ⟩ :=
    happ w x l m k0
  have hcfam_iff : ∀ i, (∀ l m, (l ∉ C ∨ (∃ j, Odd (theta j) ∧ 1 < m j)) → cfam i l m = 0) ∧
      ∀ l m k, (cfam i l m).coeff k ≠ 0 →
        weight l + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (k : ℤ) = w - (deg i : ℤ) :=
    fun i => (fourierChamberScalarWeight_iff (C : Set L) weight theta (w - (deg i : ℤ))
      (cfam i)).mp (hc2 i).1
  choose sc2 hsc2_re hsc2_act using (fun i => (hc2 i).2.1)
  choose sc2' hsc2'_re hsc2'_act using (fun i => (hc2 i).2.2)
  have hlevels : ∀ i l m, l ∉ {l : L | ∃ i j : ℕ, k ≤ i + j ∧ l - (i • s + j • q) ∈ C} →
      (c i - cfam i) l m = 0 := by
    refine fourierChamberScalarBasis_eq_zero_of_level (theta := theta) he hfin
      {l : L | ∃ i j : ℕ, k ≤ i + j ∧ l - (i • s + j • q) ∈ C} ?_ beta
      (fun i => (a i).val) ?_ ?_ ha0 (fun i => c i - cfam i) ?_
      (fun i => sc i - sc2 i) ?_ (fun i => value i - value2 i) ?_ ?_
    · intro l hl aC haC
      obtain ⟨i, j, hij, hlC⟩ := hl
      refine ⟨i, j, hij, ?_⟩
      have heq : l + aC - (i • s + j • q) = (l - (i • s + j • q)) + aC := by abel
      rw [heq]
      exact add_mem hlC haC
    · intro i l m hl
      exact (ha_iff i).1 l m (Or.inl hl)
    · intro i l m hl
      exact (ha_iff i).1 l m (Or.inr hl)
    · intro i l m hl
      rw [Pi.sub_apply, Pi.sub_apply, (hc_iff i).1 l m hl, (hcfam_iff i).1 l m hl, sub_self]
    · intro i
      have hfibincl : ∀ x : L × ℤ, {d : L | (d, (0 : ℤ)) = x}.Finite := by
        intro x
        by_cases hx : x.2 = 0
        · refine (Set.finite_singleton x.1).subset ?_
          intro d hd
          rw [Set.mem_singleton_iff]
          exact congrArg Prod.fst hd
        · refine Set.finite_empty.subset ?_
          intro d hd
          exfalso
          apply hx
          have hsnd := congrArg Prod.snd hd
          simpa using hsnd.symm
      exact fourierCoefficientReindex_sub hfibincl (hsc2_re i) (hsc_re i)
    · intro i
      exact hsub_act (hsc_act i) (hsc2_act i)
    · intro l' m' hl'
      have hnot : ∀ i j : ℕ, k ≤ i + j → l' - (i • s + j • q) ∉ C := by
        have hnex : ¬∃ i j : ℕ, k ≤ i + j ∧ l' - (i • s + j • q) ∈ C := hl'
        push_neg at hnex
        exact hnex
      have hagree := hagree_l l' m' hnot
      have hsum_eq : (∑ i, (value i - value2 i) (l', 0) m') =
          (φ w x).val (l', 0) m' - (φ w y).val (l', 0) m' := by
        rw [hx, hφy]
        simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]
      rw [hsum_eq, hagree, sub_self]
  have hdiff_zero : ∀ (i : Fin K) (d : L) (mm : J →₀ ℕ), (c i - cfam i) d mm ≠ 0 →
      ∃ i1 j1 : ℕ, k ≤ i1 + j1 ∧ d - (i1 • s + j1 • q) ∈ C := by
    intro i d mm hne
    by_contra hnot
    exact hne (hlevels i d mm hnot)
  have hvanish : ∀ i, (value' i - value2' i) (l, κ) m = 0 := by
    intro i
    have hactdiff : FourierChamberScalarAction theta (sc' i - sc2' i) (a' i).val
        (value' i - value2' i) := hsub_act (hsc'_act i) (hsc2'_act i)
    have hre : FourierCoefficientReindex (fun l : L => lam l) (c i - cfam i)
        (sc' i - sc2' i) := fourierCoefficientReindex_sub_support (hsc'_re i) (hsc2'_re i)
    have hspec := fourierChamberScalarAction_spec theta (sc' i - sc2' i) (a' i).val
      (value' i - value2' i) hactdiff (l, κ) m
    rw [hspec.2]
    apply finsum_eq_zero_of_forall_eq_zero
    rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩
    by_cases hcond : x1 + x2 = (l, κ) ∧ m1 + m2 = m ∧
        (∀ j, Odd (theta j) → m j ≤ 1)
    · rw [if_pos hcond]
      by_cases ha'0 : (a' i).val x2 m2 = 0
      · simp [ha'0]
      · have hx2E : x2.1 ∈ E := by
          by_contra hnot
          exact ha'0 ((ha'_iff i).1 x2 m2 (Or.inl hnot))
        have hfac : (sc' i - sc2' i) x1 m1 = 0 := by
          by_contra hne
          obtain ⟨d, hdlam, hdne⟩ := fourierCoefficientReindex_apply_ne_zero hre hne
          obtain ⟨i1, j1, hij, hdC⟩ := hdiff_zero i d m1 hdne
          have hdLev0 : ∃ a b : ℕ, k0 ≤ a + b ∧ d - (a • s + b • q) ∈ C :=
            ⟨i1, j1, le_trans hk0k hij, hdC⟩
          have hm1le : m1 ≤ m := by
            intro j
            have hj := congrArg (fun f : J →₀ ℕ => f j) hcond.2.1
            simp only [Finsupp.add_apply] at hj
            omega
          have hdw : weight d ≤ w + T := by
            have hex : ∃ kk, ((c i - cfam i) d m1).coeff kk ≠ 0 := by
              by_contra hcon
              push_neg at hcon
              exact hdne (Polynomial.ext fun kk => by
                have hkk := hcon kk
                simp only [Pi.sub_apply, Polynomial.coeff_sub] at hkk
                simp only [Pi.sub_apply, Polynomial.coeff_sub, Polynomial.coeff_zero]
                exact hkk)
            obtain ⟨kk, hk⟩ := hex
            rw [Pi.sub_apply, Pi.sub_apply, Polynomial.coeff_sub] at hk
            have hne1 : (c i d m1).coeff kk ≠ 0 ∨ (cfam i d m1).coeff kk ≠ 0 := by
              by_cases h1 : (c i d m1).coeff kk = 0
              · refine Or.inr (fun h2 => hk (by rw [h1, h2, sub_self]))
              · exact Or.inl h1
            have hle2 : -(m1.sum fun j e => (e : ℤ) * theta j) ≤ T :=
              fourierBulk_neg_sum_le hm1le
            have hk0' : (0 : ℤ) ≤ 2 * (kk : ℤ) := by positivity
            have hdeg : (0 : ℤ) ≤ (deg i : ℤ) := Int.natCast_nonneg _
            rcases hne1 with h1 | h1
            · have hEq := (hc_iff i).2 d m1 kk h1
              linarith
            · have hEq := (hcfam_iff i).2 d m1 kk h1
              linarith
          have hdE : l - (lam d).1 ∈ E := by
            have h1 : (lam d).1 = x1.1 := congrArg Prod.fst hdlam
            have hfst : x1.1 + x2.1 = l := congrArg Prod.fst hcond.1
            have heq : l - (lam d).1 = x2.1 := by
              rw [h1, ← hfst]; abel
            rw [heq]
            exact hx2E
          exact hk0 d hdLev0 hdw hdE
        rw [hfac]
        simp
    · rw [if_neg hcond]
  have hper : ∀ i, value' i (l, κ) m = value2' i (l, κ) m := by
    intro i
    have h := hvanish i
    simp only [Pi.sub_apply] at h
    exact sub_eq_zero.mp h
  exact calc (φ' w x).val (l, κ) m = (φ' w y).val (l, κ) m := hagree_κ κ
    _ = ∑ i, value2' i (l, κ) m := by rw [hφ'y, Finset.sum_apply, Finset.sum_apply]
    _ = ∑ i, value' i (l, κ) m :=
        Finset.sum_congr rfl (fun i _ => (hper i).symm)

end HodgeAtoms
