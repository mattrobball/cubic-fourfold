module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.shift
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.normal
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.levelchar
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.reindexshift.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.actionsum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Density half of the chamber words theorem: every chamber piece element
agrees, off level `k`, with `φ` of a finite sum of words `word n₊ n₋` of the
scalar coefficients cut outside the level and sorted by their `g`-value. -/
theorem fourierChamberWords_dense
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
    (w : ℤ) (k : ℕ) :
    ∀ x : fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
        (fun l => weight l.1) theta w,
      ∃ v : G w, ∀ (l : L) (m : J →₀ ℕ), (∀ i j : ℕ, k ≤ i + j → l - (i • s + j • q) ∉ C) →
        x.val (l, 0) m = (φ w v).val (l, 0) m := by
  intro x
  classical
  set Lev : Set L := {l | ∃ i j : ℕ, k ≤ i + j ∧ l - (i • s + j • q) ∈ C} with hLevdef
  set T : Finset ℤ := Finset.Ico (-(k : ℤ) + 1) (k : ℤ) with hTdef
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
  obtain ⟨c, ⟨hcw, value_c, hscalar_c_ex, hx_eq⟩, -⟩ :=
    fourierChamberScalarBasis (deg := weight) (d := deg) (beta := beta) (a := a)
      (u := x) he hfin hbeta ha0
  choose scalar_c hscalar_c_re hscalar_c_act using hscalar_c_ex
  have hscalar_c0 : ∀ t l m, scalar_c t (l, 0) m = c t l m :=
    fun t l m => fourierCoefficientReindex_apply_of_injective (hscalar_c_re t)
      (fun a b h => congrArg Prod.fst h) l m
  have hc_suppC : ∀ t l m, l ∉ C → c t l m = 0 := by
    intro t l m hl
    exact ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hcw t)).1 l m
      (Or.inl (fun h => hl (SetLike.mem_coe.mp h)))
  have hs_c : ∀ t x m, x.2 ≠ 0 ∨ x.1 ∉ C → scalar_c t x m = 0 := by
    intro t x m hx
    obtain ⟨l, kk⟩ := x
    rcases hx with hk | hl
    · apply fourierCoefficientReindex_eq_zero (hscalar_c_re t) (l, kk) m
      intro d hd
      exfalso
      apply hk
      have h2 : (0 : ℤ) = kk := congrArg Prod.snd hd
      exact h2.symm
    · by_cases hk2 : kk = 0
      · subst hk2
        rw [hscalar_c0]
        exact hc_suppC t l m hl
      · apply fourierCoefficientReindex_eq_zero (hscalar_c_re t) (l, kk) m
        intro d hd
        exfalso
        apply hk2
        have h2 : (0 : ℤ) = kk := congrArg Prod.snd hd
        exact h2.symm
  have hcout_ex : ∀ t, ∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : L => ((l, (0 : ℤ)) : L × ℤ))
        (fun l m => if l ∈ Lev then 0 else c t l m) scalar ∧
      (∀ l m, scalar (l, 0) m = if l ∈ Lev then 0 else c t l m) ∧
      ∀ l kk m, kk ≠ 0 → scalar (l, kk) m = 0 :=
    fun t => fourierCoefficientReindex_exists_inclusion _
  choose scalar_out hscalar_out_re hscalar_out0 hscalar_outK using hcout_ex
  have hs_out : ∀ t x m, x.2 ≠ 0 ∨ x.1 ∉ C → scalar_out t x m = 0 := by
    intro t x m hx
    obtain ⟨l, kk⟩ := x
    rcases hx with hk | hl
    · exact hscalar_outK t l kk m hk
    · by_cases hk2 : kk = 0
      · subst hk2
        rw [hscalar_out0]
        by_cases hlLev : l ∈ Lev
        · rw [if_pos hlLev]
        · rw [if_neg hlLev]
          exact hc_suppC t l m hl
      · exact hscalar_outK t l kk m hk2
  have hvalue_out_ex : ∀ t, ∃ v : (L × ℤ) → (J →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing F ℂ),
      FourierChamberScalarAction theta (scalar_out t) (a t).val v ∧
      (∀ l kk m, kk ≠ 0 → v (l, kk) m = 0) ∧
      ∀ l m, v (l, 0) m =
        ∑ p ∈ fourierChamberScalarBasisParts C e hfin l m,
          (if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkKoszulSign theta
                (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              (Polynomial.map (algebraMap ℂ _) (scalar_out t (p.1, 0) p.2.1) *
                (a t).val (l - p.1, 0) p.2.2)
            else 0) :=
    fun t => fourierChamberScalarBasis_action_exists he hfin (hs_out t) (ha_supp t)
  choose value_out hvalue_out_act hvalue_outK hvalue_out_exp using hvalue_out_ex
  set Cn : ℤ → Fin K → L → (J →₀ ℕ) → Polynomial ℂ :=
    fun n t d mm => if (d ∈ Q ∧ d + (n.toNat • s + (-n).toNat • q) ∉ Lev) then
      c t (d + (n.toNat • s + (-n).toNat • q)) mm else 0 with hCndef
  have hCn_weight : ∀ n t, FourierChamberScalarWeight (Q : Set L) weight theta
      (w - weight (n.toNat • s + (-n).toNat • q) - deg t) (Cn n t) := by
    intro n t
    obtain ⟨hc1, hc2⟩ := (fourierChamberScalarWeight_iff _ _ _ _ _).mp (hcw t)
    refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr ⟨?_, ?_⟩
    · intro d mm hd
      show (if (d ∈ Q ∧ d + (n.toNat • s + (-n).toNat • q) ∉ Lev) then
        c t (d + (n.toNat • s + (-n).toNat • q)) mm else 0) = 0
      by_cases hcond : d ∈ Q ∧ d + (n.toNat • s + (-n).toNat • q) ∉ Lev
      · rw [if_pos hcond]
        rcases hd with hdQ | hodd
        · exfalso
          exact hdQ (SetLike.mem_coe.mpr hcond.1)
        · exact hc1 _ mm (Or.inr hodd)
      · rw [if_neg hcond]
    · intro d mm kk hne
      have hne' : ((if (d ∈ Q ∧ d + (n.toNat • s + (-n).toNat • q) ∉ Lev) then
          c t (d + (n.toNat • s + (-n).toNat • q)) mm else 0) : Polynomial ℂ).coeff kk ≠ 0 :=
        hne
      by_cases hcond : d ∈ Q ∧ d + (n.toNat • s + (-n).toNat • q) ∉ Lev
      · rw [if_pos hcond] at hne'
        have h2 := hc2 (d + (n.toNat • s + (-n).toNat • q)) mm kk hne'
        simp only [map_add] at h2 ⊢
        linarith
      · rw [if_neg hcond] at hne'
        simp at hne'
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
        show (if ((l - (n.toNat • s + (-n).toNat • q)) ∈ Q ∧
            (l - (n.toNat • s + (-n).toNat • q)) + (n.toNat • s + (-n).toNat • q) ∉ Lev) then
          c t ((l - (n.toNat • s + (-n).toNat • q)) +
            (n.toNat • s + (-n).toNat • q)) m else 0) = 0
        by_cases hcond : (l - (n.toNat • s + (-n).toNat • q)) ∈ Q ∧
            (l - (n.toNat • s + (-n).toNat • q)) +
              (n.toNat • s + (-n).toNat • q) ∉ Lev
        · rw [if_pos hcond, sub_add_cancel]
          exact hc_suppC t l m hl
        · rw [if_neg hcond]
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
              (Polynomial.map (algebraMap ℂ _) (scalar_n n t (p.1, 0) p.2.1) *
                (a t).val (l - p.1, 0) p.2.2)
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
  have hscalar_sum : ∀ t x m, scalar_out t x m = ∑ n ∈ T, scalar_n n t x m := by
    intro t x m
    obtain ⟨l, kk⟩ := x
    by_cases hk : kk = 0
    · subst hk
      rw [hscalar_out0]
      by_cases hlLev : l ∈ Lev
      · rw [if_pos hlLev]
        symm
        apply Finset.sum_eq_zero
        intro n _
        rw [hscalar_n0]
        show (if ((l - (n.toNat • s + (-n).toNat • q)) ∈ Q ∧
            (l - (n.toNat • s + (-n).toNat • q)) +
              (n.toNat • s + (-n).toNat • q) ∉ Lev) then
          c t ((l - (n.toNat • s + (-n).toNat • q)) +
            (n.toNat • s + (-n).toNat • q)) m else 0) = 0
        rw [if_neg]
        intro hcond
        have h2 := hcond.2
        rw [sub_add_cancel] at h2
        exact h2 hlLev
      · rw [if_neg hlLev]
        by_cases hlC : l ∈ C
        · obtain ⟨d, hdQ, hl_eq⟩ :=
            fourierChamberWords_normalForm hy hC hgQ hgs hgq l hlC
          have hn0T : (g l) ∈ T := by
            have hlt : (g l).natAbs < k := by
              by_contra hge
              push_neg at hge
              apply hlLev
              rw [hl_eq]
              exact (fourierChamberWords_mem_level_iff hQ hC hgQ hgs hgq hdQ).mpr
                ⟨0, by simpa using hge, by simpa using hdQ⟩
            rw [hTdef, Finset.mem_Ico]
            omega
          have hterm_eq : Cn (g l) t (l - ((g l).toNat • s + (-(g l)).toNat • q)) m =
              c t l m := by
            show (if ((l - ((g l).toNat • s + (-(g l)).toNat • q)) ∈ Q ∧
                (l - ((g l).toNat • s + (-(g l)).toNat • q)) +
                  ((g l).toNat • s + (-(g l)).toNat • q) ∉ Lev) then
              c t ((l - ((g l).toNat • s + (-(g l)).toNat • q)) +
                ((g l).toNat • s + (-(g l)).toNat • q)) m else 0) = c t l m
            have hd_eq : l - ((g l).toNat • s + (-(g l)).toNat • q) = d := by
              nth_rewrite 1 [hl_eq]
              exact add_sub_cancel_right d _
            rw [if_pos ⟨by rw [hd_eq]; exact hdQ, by rw [sub_add_cancel]; exact hlLev⟩,
              sub_add_cancel]
          calc c t l m
              = Cn (g l) t (l - ((g l).toNat • s + (-(g l)).toNat • q)) m := hterm_eq.symm
            _ = ∑ n ∈ T, Cn n t (l - (n.toNat • s + (-n).toNat • q)) m := by
                symm
                apply Finset.sum_eq_single (g l)
                · intro n _ hnne
                  show Cn n t (l - (n.toNat • s + (-n).toNat • q)) m = 0
                  show (if ((l - (n.toNat • s + (-n).toNat • q)) ∈ Q ∧
                      (l - (n.toNat • s + (-n).toNat • q)) +
                        (n.toNat • s + (-n).toNat • q) ∉ Lev) then
                    c t ((l - (n.toNat • s + (-n).toNat • q)) +
                      (n.toNat • s + (-n).toNat • q)) m else 0) = 0
                  rw [if_neg]
                  intro hcond
                  have hg1 := hgQ _ hcond.1
                  rw [map_sub, fourierChamberShift_g hgs hgq n] at hg1
                  exact hnne (by omega)
                · intro hnot
                  exact absurd hn0T hnot
            _ = ∑ n ∈ T, scalar_n n t (l, 0) m :=
                Finset.sum_congr rfl (fun n _ => (hscalar_n0 n t l m).symm)
        · rw [hc_suppC t l m hlC]
          symm
          apply Finset.sum_eq_zero
          intro n _
          rw [hscalar_n0]
          show (if ((l - (n.toNat • s + (-n).toNat • q)) ∈ Q ∧
              (l - (n.toNat • s + (-n).toNat • q)) +
                (n.toNat • s + (-n).toNat • q) ∉ Lev) then
            c t ((l - (n.toNat • s + (-n).toNat • q)) +
              (n.toNat • s + (-n).toNat • q)) m else 0) = 0
          by_cases hcond : (l - (n.toNat • s + (-n).toNat • q)) ∈ Q ∧
              (l - (n.toNat • s + (-n).toNat • q)) +
                (n.toNat • s + (-n).toNat • q) ∉ Lev
          · rw [if_pos hcond, sub_add_cancel]
            exact hc_suppC t l m hlC
          · rw [if_neg hcond]
    · rw [hscalar_outK t l kk m hk]
      exact (Finset.sum_eq_zero (fun n _ => hscalar_nK n t l kk m hk)).symm
  have hvalue_out_sum : ∀ t l m, value_out t (l, 0) m =
      ∑ n ∈ T, value_n n t (l, 0) m := by
    intro t l m
    have hfun : scalar_out t = ∑ n ∈ T, scalar_n n t := by
      funext x mm
      rw [hscalar_sum t x mm]
      simp only [Finset.sum_apply]
    have hact_out_sum : FourierChamberScalarAction theta (∑ n ∈ T, scalar_n n t)
        (a t).val (value_out t) := by
      rw [← hfun]
      exact hvalue_out_act t
    exact fourierChamberScalarAction_sum_apply he hfin
      (fun n _ x mm hx => hs_n n t x mm hx) (ha_supp t)
      (fun n _ => hvalue_n_act n t) hact_out_sum l m
  have hsubtype : (⟨∑ n ∈ T, word n.toNat (-n).toNat (Cn n),
        sum_mem (fun n _ => hv_n n)⟩ : G w) =
      ∑ n ∈ T, ⟨word n.toNat (-n).toNat (Cn n), hv_n n⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum]
  have hφv : ∀ l m, (φ w ⟨∑ n ∈ T, word n.toNat (-n).toNat (Cn n),
        sum_mem (fun n _ => hv_n n)⟩).val (l, 0) m =
      ∑ n ∈ T, ∑ t, value_n n t (l, 0) m := by
    intro l m
    calc (φ w ⟨∑ n ∈ T, word n.toNat (-n).toNat (Cn n),
          sum_mem (fun n _ => hv_n n)⟩).val (l, 0) m
        = ∑ n ∈ T, (φ w ⟨word n.toNat (-n).toNat (Cn n), hv_n n⟩).val (l, 0) m := by
          rw [hsubtype]
          simp only [map_sum, Submodule.coe_sum, Finset.sum_apply]
      _ = ∑ n ∈ T, ∑ t, value_n n t (l, 0) m :=
          Finset.sum_congr rfl (fun n _ => by
            simp only [hφ_n n, Finset.sum_apply])
  refine ⟨⟨∑ n ∈ T, word n.toNat (-n).toNat (Cn n), sum_mem (fun n _ => hv_n n)⟩, ?_⟩
  intro l m hlout
  have hlLev : l ∉ Lev := (hout l).mp hlout
  have hx_eq' : x.val (l, 0) m = ∑ t, value_c t (l, 0) m := by
    have h := congrFun (congrFun hx_eq (l, 0)) m
    simpa [Finset.sum_apply] using h
  have hvc_vo : (∑ t, value_c t (l, 0) m) = ∑ t, value_out t (l, 0) m := by
    apply Finset.sum_congr rfl
    intro t _
    have hexp_c := fourierChamberScalarBasis_action_expand he hfin (hs_c t) (ha_supp t)
      (hscalar_c_act t) l m
    have hexp_o := fourierChamberScalarBasis_action_expand he hfin (hs_out t) (ha_supp t)
      (hvalue_out_act t) l m
    rw [hexp_c, hexp_o]
    congr 1
    · rw [hscalar_out0, hscalar_c0, if_neg hlLev]
    · apply Finset.sum_congr rfl
      intro p hp
      have hpmem := (fourierChamberScalarBasisParts_mem he hfin).mp
        (Finset.mem_of_mem_erase hp)
      have hp1Lev : p.1 ∉ Lev := by
        intro hp1
        apply hlLev
        have hmem := fourierChamberWords_level_add_mem hp1 hpmem.2.1
        have heq : p.1 + (l - p.1) = l := by abel
        rwa [heq] at hmem
      rw [hscalar_out0, hscalar_c0, if_neg hp1Lev]
  calc x.val (l, 0) m = ∑ t, value_c t (l, 0) m := hx_eq'
    _ = ∑ t, value_out t (l, 0) m := hvc_vo
    _ = ∑ t, ∑ n ∈ T, value_n n t (l, 0) m :=
        Finset.sum_congr rfl (fun t _ => hvalue_out_sum t l m)
    _ = ∑ n ∈ T, ∑ t, value_n n t (l, 0) m := Finset.sum_comm
    _ = (φ w ⟨∑ n ∈ T, word n.toNat (-n).toNat (Cn n),
        sum_mem (fun n _ => hv_n n)⟩).val (l, 0) m := (hφv l m).symm

end HodgeAtoms
