module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.levels
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.assoc
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.finiteness
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.action_add
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.reindex_mul
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.projection_formula
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api

public section

namespace HodgeAtoms

/-- A second linear map on the source of a chamber frame that is compatible with the frame
expansions of a dense set of elements is linear over the chamber scalars. -/
@[blueprint "fourier_chamber_frame_scalar_linear"]
theorem fourierChamberFrame_scalar_linear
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
    (u : ℤ) (c : L → (J →₀ ℕ) → Polynomial ℂ)
    (hc : FourierChamberScalarWeight (C : Set L) weight theta u c) :
    ∃ c₀ c₁ : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) c c₀ ∧
      FourierCoefficientReindex (fun l : L => lam l) c c₁ ∧
      ∀ (w : ℤ) (x : U w) (y : U (u + w)),
        FourierChamberScalarAction (H := OrdinaryCohomologyRing F ℂ) theta c₀
          (φ w x).val (φ (u + w) y).val →
        FourierChamberScalarAction (H := OrdinaryCohomologyRing F' ℂ) theta c₁
          (φ' w x).val (φ' (u + w) y).val := by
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
  have hc_iff := (fourierChamberScalarWeight_iff (C : Set L) weight theta u c).mp hc
  have ha_supp : ∀ i x m, x.2 ≠ 0 ∨ x.1 ∉ C → (a i).val x m = 0 := by
    intro i x m hx
    have hiff := (mem_fourierTargetPositivePiece_iff).mp (a i).property
    apply hiff.1
    rcases hx with h | h
    · exact Or.inl (fun hall => h hall.2)
    · exact Or.inl (fun hall => h hall.1)
  have ha'_suppE : ∀ i x m, x.1 ∉ E → (a' i).val x m = 0 := by
    intro i x m hx
    have hiff := (mem_fourierTargetPositivePiece_iff).mp (a' i).property
    exact hiff.1 x m (Or.inl hx)
  obtain ⟨c₀, hc₀re, -, -⟩ := fourierCoefficientReindex_exists_inclusion c
  obtain ⟨c₁, hc₁re⟩ := fourierCoefficientReindex_exists_lam hE hc
  refine ⟨c₀, c₁, hc₀re, hc₁re, ?_⟩
  intro w x y hxy
  have hbasis := fourierChamberScalarBasis (beta := beta) (deg := weight) (d := deg)
    (a := a) he hfin hbeta ha0 (u := φ w x)
  obtain ⟨cfam, hcfamprop, -⟩ := hbasis
  obtain ⟨hwfam, valueX, hvalX, hsumX⟩ := hcfamprop
  have hwfam_iff : ∀ i, (∀ l m, (l ∉ C ∨ (∃ j, Odd (theta j) ∧ 1 < m j)) →
        cfam i l m = 0) ∧
      ∀ l m k, (cfam i l m).coeff k ≠ 0 →
        weight l + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (k : ℤ) = w - (deg i : ℤ) :=
    fun i => (fourierChamberScalarWeight_iff (C : Set L) weight theta (w - (deg i : ℤ))
      (cfam i)).mp (hwfam i)
  choose scX hscX_re hscX_act using hvalX
  have hexlamX : ∀ i, ∃ sc' : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : L => lam l) (cfam i) sc' ∧
      ∃ val' : (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ),
        FourierChamberScalarAction (H := OrdinaryCohomologyRing F' ℂ) theta sc'
          (a' i).val val' := by
    intro i
    obtain ⟨sc', hsc'⟩ := fourierCoefficientReindex_exists_lam hE (hwfam i)
    obtain ⟨val', hval'⟩ :=
      fourierChamberFrame_action_exists_lam hE (hwfam i) hsc' (ha'_suppE i)
    exact ⟨sc', hsc', val', hval'⟩
  choose scX' hscX'_re valX' hvalX'_act using hexlamX
  have hprojX : (φ' w x).val = ∑ i, valX' i :=
    fourierChamberFrame_projection_formula C s q hs hq hs0 hq0 e he hfin weight theta beta deg
      hbeta a ha0 E weight' lam hlam hE ρ a' φ φ' happ w x cfam valueX valX'
      (fun i => ⟨hwfam i, ⟨scX i, hscX_re i, hscX_act i⟩,
        ⟨scX' i, hscX'_re i, hvalX'_act i⟩⟩) hsumX
  have hcciex : ∀ i, ∃ cci : L → (J →₀ ℕ) → Polynomial ℂ,
      FourierChamberScalarAction (H := ℂ) theta c (cfam i) cci :=
    fun i => fourierChamberFrame_convolution_exists he hfin
      (fun d mm hd => hc_iff.1 d mm (Or.inl hd))
      (fun d mm hd => (hwfam_iff i).1 d mm (Or.inl hd))
  choose cci hacci using hcciex
  have hwcci : ∀ i, FourierChamberScalarWeight (C : Set L) weight theta
      (u + (w - (deg i : ℤ))) (cci i) :=
    fun i => fourierChamberScalarAction_weight hc (hwfam i) (hacci i)
  choose CCi hCCi_re hCCi_apply hCCi_zero using
    (fun i => fourierCoefficientReindex_exists_inclusion (cci i))
  have hCCi_supp : ∀ i x mm, x.2 ≠ 0 ∨ x.1 ∉ C → CCi i x mm = 0 :=
    fun i => fourierCoefficientReindex_inclusion_supp (hCCi_re i)
      (fun d mm hd =>
        ((fourierChamberScalarWeight_iff (C : Set L) weight theta (u + (w - (deg i : ℤ)))
          (cci i)).mp (hwcci i)).1 d mm (Or.inl hd))
  have hc₀_supp : ∀ x mm, x.2 ≠ 0 ∨ x.1 ∉ C → c₀ x mm = 0 :=
    fourierCoefficientReindex_inclusion_supp hc₀re
      (fun d mm hd => hc_iff.1 d mm (Or.inl hd))
  have hWiex : ∀ i, ∃ Wi : (L × ℤ) → (J →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing F ℂ),
      FourierChamberScalarAction (H := OrdinaryCohomologyRing F ℂ) theta (CCi i)
        (a i).val Wi := by
    intro i
    obtain ⟨Wi, hWi, -, -⟩ :=
      fourierChamberScalarBasis_action_exists he hfin (hCCi_supp i) (ha_supp i)
    exact ⟨Wi, hWi⟩
  choose Wi hWi_act using hWiex
  have hAssoc1 : ∀ i, FourierChamberScalarAction (H := OrdinaryCohomologyRing F ℂ) theta c₀
      (valueX i) (Wi i) := by
    intro i
    exact fourierChamberScalarAction_assoc theta c₀ (scX i) (CCi i) (a i).val (valueX i)
      (Wi i)
      (fourierChamberFrame_chamber_triple_finite (theta := theta) he hfin hc₀_supp
        (fourierCoefficientReindex_inclusion_supp (hscX_re i)
          (fun d mm hd => (hwfam_iff i).1 d mm (Or.inl hd))) (ha_supp i))
      (fourierChamberScalarAction_inclusion (hacci i) hc₀re (hscX_re i) (hCCi_re i))
      (hscX_act i) (hWi_act i)
  have hsumAct1 : FourierChamberScalarAction (H := OrdinaryCohomologyRing F ℂ) theta c₀
      (φ w x).val (∑ i, Wi i) := by
    rw [hsumX]
    exact fourierChamberScalarAction_sum_input Finset.univ (fun i _ => hAssoc1 i)
  have hWi_sum : (∑ i, Wi i) = (φ (u + w) y).val :=
    fourierChamberScalarAction_unique hsumAct1 hxy
  have hwcci' : ∀ i, FourierChamberScalarWeight (C : Set L) weight theta
      ((u + w) - (deg i : ℤ)) (cci i) := by
    intro i
    rw [show (u + w) - (deg i : ℤ) = u + (w - (deg i : ℤ)) from by ring]
    exact hwcci i
  have hexlamY : ∀ i, ∃ sc' : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : L => lam l) (cci i) sc' ∧
      ∃ val' : (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ),
        FourierChamberScalarAction (H := OrdinaryCohomologyRing F' ℂ) theta sc'
          (a' i).val val' := by
    intro i
    obtain ⟨sc', hsc'⟩ := fourierCoefficientReindex_exists_lam hE (hwcci' i)
    obtain ⟨val', hval'⟩ :=
      fourierChamberFrame_action_exists_lam hE (hwcci' i) hsc' (ha'_suppE i)
    exact ⟨sc', hsc', val', hval'⟩
  choose lcci hlcci_re valY' hvalY'_act using hexlamY
  have hprojY : (φ' (u + w) y).val = ∑ i, valY' i :=
    fourierChamberFrame_projection_formula C s q hs hq hs0 hq0 e he hfin weight theta beta deg
      hbeta a ha0 E weight' lam hlam hE ρ a' φ φ' happ (u + w) y cci Wi valY'
      (fun i => ⟨hwcci' i, ⟨CCi i, hCCi_re i, hWi_act i⟩,
        ⟨lcci i, hlcci_re i, hvalY'_act i⟩⟩) hWi_sum.symm
  have hAssoc2 : ∀ i, FourierChamberScalarAction (H := OrdinaryCohomologyRing F' ℂ) theta c₁
      (valX' i) (valY' i) := by
    intro i
    have hcc2 : FourierChamberScalarAction (H := ℂ) theta c₁ (scX' i) (lcci i) := by
      refine fourierCoefficientReindex_mul (fun a b => map_add lam a b) (hacci i) hc₁re
        (hscX'_re i) (hlcci_re i) ?_ ?_
      · intro x m
        exact fourierChamberFrame_lam_pair_finite he hfin hE hc (hwfam i) x m
      · intro x m
        refine Set.Finite.subset ((fourierChamberFrame_lam_pair_finite he hfin hE hc
          (hwfam i) x m).image
            (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
              ((lam p.1.1, p.1.2), (lam p.2.1, p.2.2)))) ?_
        rintro p ⟨hsumx, hsumm, hc1ne, hscne⟩
        obtain ⟨d₁, hd₁lam, hd₁ne⟩ :=
          fourierCoefficientReindex_apply_ne_zero hc₁re hc1ne
        obtain ⟨d₂, hd₂lam, hd₂ne⟩ :=
          fourierCoefficientReindex_apply_ne_zero (hscX'_re i) hscne
        refine ⟨((d₁, p.1.2), (d₂, p.2.2)), ⟨?_, hsumm, hd₁ne, hd₂ne⟩, ?_⟩
        · rw [hd₁lam, hd₂lam]
          exact hsumx
        · exact Prod.ext (Prod.ext hd₁lam rfl) (Prod.ext hd₂lam rfl)
    exact fourierChamberScalarAction_assoc theta c₁ (scX' i) (lcci i) (a' i).val
      (valX' i) (valY' i)
      (fourierChamberFrame_lam_triple_finite he hfin hE hc (hwfam i) hc₁re (hscX'_re i)
        (ha'_suppE i)) hcc2 (hvalX'_act i) (hvalY'_act i)
  have hsumAct2 : FourierChamberScalarAction (H := OrdinaryCohomologyRing F' ℂ) theta c₁
      (φ' w x).val (φ' (u + w) y).val := by
    rw [hprojX, hprojY]
    exact fourierChamberScalarAction_sum_input Finset.univ (fun i _ => hAssoc2 i)
  exact hsumAct2

end HodgeAtoms
