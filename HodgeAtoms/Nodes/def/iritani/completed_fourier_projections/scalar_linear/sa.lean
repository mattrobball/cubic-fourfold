module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.projection
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.projection_rho_zero
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api

public section

namespace HodgeAtoms

/-- Assembly of the chamber-frame scalar linearity conclusion for the blowup, base and center
projections from the two approximation hypotheses: the blowup scalar reindexing determines the
scalar, the product is realized by a preimage under the blowup isomorphism, and the base and
center compatibilities follow from `fourier_chamber_frame_scalar_linear` (at shift zero for
the base, via the rho-zero form) and its shifted form for the center. -/
@[blueprint "completed_fourier_projections_scalar_linear_sa"]
theorem completedFourierProjections_scalar_linear_sa
    {F F' F'' Λ J : Type} [TopologicalSpace F] [TopologicalSpace F'] [TopologicalSpace F'']
    [AddCommGroup Λ] [LinearOrder J] {K : ℕ} {ρ : ℤ} {ι : Type}
    (Ct QW : AddSubmonoid Λ) (wt : Λ →+ ℤ) (weight' : (Λ × ℤ) →+ ℤ) (lam : Λ →+ Λ × ℤ)
    (theta : J → ℤ) (e : Λ →+ ℝ)
    (he : ∀ l, l ∈ Ct → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ Ct ∧ e l < t}.Finite)
    (Sgen qgen : Λ) (hsgen : Sgen ∈ Ct) (hqgen : qgen ∈ Ct) (hs0 : Sgen ≠ 0) (hq0 : qgen ≠ 0)
    (hlam : ∀ l, weight' (lam l) = wt l)
    (hE : ∀ (l : Λ) (B : ℤ), {d | d ∈ Ct ∧ wt d ≤ B ∧ l - (lam d).1 ∈ QW}.Finite)
    (beta : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing F ℂ)) (deg : Fin K → ℕ)
    (hbeta : ∀ i n, n ≠ deg i → (beta i) n = 0)
    {U : ℤ → Type} [∀ w, AddCommGroup (U w)] [∀ w, Module ℂ (U w)]
    (projT : ∀ w, U w ≃ₗ[ℂ] fourierTargetPositivePiece F Λ J (fun l => l.1 ∈ Ct ∧ l.2 = 0)
      (fun l => wt l.1) theta w)
    (projB : ∀ w, U w →ₗ[ℂ] fourierTargetPositivePiece F' Λ J (fun l => l.1 ∈ QW) weight' theta w)
    (projZ : ∀ (a : ι) (w : ℤ), U w →ₗ[ℂ] fourierTargetPositivePiece F'' Λ J
      (fun l => l.1 ∈ QW) weight' theta (w - ρ))
    (a : ∀ i, fourierTargetPositivePiece F Λ J (fun l => l.1 ∈ Ct ∧ l.2 = 0)
      (fun l => wt l.1) theta ((deg i : ℤ)))
    (ha0 : ∀ i, (a i).val (0, 0) 0 = Polynomial.C (beta i))
    (aB : ∀ i, fourierTargetPositivePiece F' Λ J (fun l => l.1 ∈ QW) weight' theta ((deg i : ℤ)))
    (aZ : ∀ (j : ι) (i : Fin K), fourierTargetPositivePiece F'' Λ J (fun l => l.1 ∈ QW)
      weight' theta ((deg i : ℤ) - ρ))
    (happB0 : ∀ (w : ℤ) (x : U w) (l : Λ) (m : J →₀ ℕ) (k₀ : ℕ),
      ∃ k, k₀ ≤ k ∧ ∃ (y : U w) (c : Fin K → Λ → (J →₀ ℕ) → Polynomial ℂ)
        (value : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
        (value' : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ)),
        (∀ i, FourierChamberScalarWeight (Ct : Set Λ) wt theta (w - deg i) (c i) ∧
          (∃ scalar : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) (c i) scalar ∧
            FourierChamberScalarAction theta scalar (a i).val (value i)) ∧
          ∃ scalar : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            FourierCoefficientReindex (fun l : Λ => lam l) (c i) scalar ∧
            FourierChamberScalarAction theta scalar (aB i).val (value' i)) ∧
        (projT w y).val = ∑ i, value i ∧ (projB w y).val = ∑ i, value' i ∧
        (∀ (l' : Λ) (m' : J →₀ ℕ), (∀ i j : ℕ, k ≤ i + j → l' - (i • Sgen + j • qgen) ∉ Ct) →
          (projT w x).val (l', 0) m' = (projT w y).val (l', 0) m') ∧
        ∀ κ : ℤ, (projB w x).val (l, κ) m = (projB w y).val (l, κ) m)
    (happZ : ∀ (j : ι) (w : ℤ) (x : U w) (l : Λ) (m : J →₀ ℕ) (k₀ : ℕ),
      ∃ k, k₀ ≤ k ∧ ∃ (y : U w) (c : Fin K → Λ → (J →₀ ℕ) → Polynomial ℂ)
        (value : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
        (value' : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F'' ℂ)),
        (∀ i, FourierChamberScalarWeight (Ct : Set Λ) wt theta (w - deg i) (c i) ∧
          (∃ scalar : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) (c i) scalar ∧
            FourierChamberScalarAction theta scalar (a i).val (value i)) ∧
          ∃ scalar : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            FourierCoefficientReindex (fun l : Λ => lam l) (c i) scalar ∧
            FourierChamberScalarAction theta scalar (aZ j i).val (value' i)) ∧
        (projT w y).val = ∑ i, value i ∧ (projZ j w y).val = ∑ i, value' i ∧
        (∀ (l' : Λ) (m' : J →₀ ℕ), (∀ i j : ℕ, k ≤ i + j → l' - (i • Sgen + j • qgen) ∉ Ct) →
          (projT w x).val (l', 0) m' = (projT w y).val (l', 0) m') ∧
        ∀ κ : ℤ, (projZ j w x).val (l, κ) m = (projZ j w y).val (l, κ) m)
    (u : ℤ) (c : Λ → (J →₀ ℕ) → Polynomial ℂ)
    (hc : FourierChamberScalarWeight (Ct : Set Λ) wt theta u c) :
    ∃ cT cLa : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) c cT ∧
      FourierCoefficientReindex (fun l : Λ => lam l) c cLa ∧
      ∀ (w : ℤ) (vv : U w), ∃ cv : U (u + w),
        FourierChamberScalarAction theta cT (projT w vv).val (projT (u + w) cv).val ∧
        FourierChamberScalarAction theta cLa (projB w vv).val (projB (u + w) cv).val ∧
        ∀ j, FourierChamberScalarAction theta cLa (projZ j w vv).val (projZ j (u + w) cv).val := by
  obtain ⟨cT, cLaB, hrecT, hrecLaB, hactB⟩ := fourierChamberFrame_scalar_linear_rho_zero Ct Sgen qgen
    hsgen hqgen hs0 hq0 e he hfin wt theta beta deg hbeta a ha0 QW weight' lam hlam hE aB
    (fun w => (projT w).toLinearMap) projB happB0 u c hc
  refine ⟨cT, cLaB, hrecT, hrecLaB, fun w vv => ?_⟩
  have hs_cT : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ Ct → cT x m = 0 := by
    intro x m hx
    rcases hx with hx2 | hx1
    · exact fourierCoefficientReindex_eq_zero hrecT x m
        (fun d hd => (hx2 (congrArg Prod.snd hd).symm).elim)
    · by_cases hx0 : x.2 = 0
      · obtain ⟨l1, rfl⟩ : ∃ l1, x = (l1, 0) := ⟨x.1, Prod.ext rfl hx0⟩
        have hceq := fourierCoefficientReindex_apply_of_injective hrecT
          (fun a b h => congrArg Prod.fst h) l1 m
        rw [hceq]
        exact ((fourierChamberScalarWeight_iff _ _ _ _ _).mp hc).1 l1 m (Or.inl hx1)
      · exact fourierCoefficientReindex_eq_zero hrecT x m
          (fun d hd => (hx0 (congrArg Prod.snd hd).symm).elim)
  have ha_tower : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ Ct → (projT w vv).val x m = 0 := by
    intro x m hx
    have hmem := mem_fourierTargetPositivePiece_iff.mp (projT w vv).2
    exact hmem.1 x m (Or.inl (fun h => hx.elim (fun h2 => h2 h.2) (fun h1 => h1 h.1)))
  have hswt_cT : ∀ x m k, (cT x m).coeff k ≠ 0 →
      (fun l : Λ × ℤ => wt l.1) x + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (k : ℤ) = u := by
    intro x m k hk
    have hne : cT x m ≠ 0 := fun h => hk (by simp [h])
    have hx2 : x.2 = 0 := by_contra (fun h => hne (hs_cT x m (Or.inl h)))
    obtain ⟨l1, rfl⟩ : ∃ l1, x = (l1, 0) := ⟨x.1, Prod.ext rfl hx2⟩
    have hceq := fourierCoefficientReindex_apply_of_injective hrecT
      (fun a b h => congrArg Prod.fst h) l1 m
    have hk' : (c l1 m).coeff k ≠ 0 := hceq ▸ hk
    exact ((fourierChamberScalarWeight_iff _ _ _ _ _).mp hc).2 l1 m k hk'
  obtain ⟨p, hpact, hp0, -⟩ := fourierChamberScalarBasis_action_exists he hfin hs_cT ha_tower
  have hadd : ∀ x y : Λ × ℤ, (fun l : Λ × ℤ => wt l.1) (x + y)
      = (fun l : Λ × ℤ => wt l.1) x + (fun l : Λ × ℤ => wt l.1) y :=
    fun x y => map_add wt x.1 y.1
  have hpmem := fourierChamberScalarAction_mem_piece hadd hs_cT ha_tower
    hswt_cT (projT w vv).2 hpact hp0
  have hcvT : FourierChamberScalarAction theta cT (projT w vv).val
      (projT (u + w) ((projT (u + w)).symm ⟨p, hpmem⟩)).val := by
    rw [LinearEquiv.apply_symm_apply]
    exact hpact
  refine ⟨(projT (u + w)).symm ⟨p, hpmem⟩, hcvT, hactB w vv _ hcvT, fun j => ?_⟩
  obtain ⟨c0j, c1j, hrec0j, hrec1j, hactj⟩ := fourierChamberFrame_scalar_linear Ct Sgen qgen
    hsgen hqgen hs0 hq0 e he hfin wt theta beta deg hbeta a ha0 QW weight' lam hlam hE ρ
    (aZ j) (fun w => (projT w).toLinearMap) (projZ j) (happZ j) u c hc
  have hc1 : c1j = cLaB := by
    funext x m
    exact (fourierCoefficientReindex_eq_fibreSum hrec1j x m).trans
      (fourierCoefficientReindex_eq_fibreSum hrecLaB x m).symm
  have hc0 : c0j = cT := by
    funext x m
    exact (fourierCoefficientReindex_eq_fibreSum hrec0j x m).trans
      (fourierCoefficientReindex_eq_fibreSum hrecT x m).symm
  have hres := hactj w vv _ (by rw [hc0]; exact hcvT)
  rwa [hc1] at hres

end HodgeAtoms
