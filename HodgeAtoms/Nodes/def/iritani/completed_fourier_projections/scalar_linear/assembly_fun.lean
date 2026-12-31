module

public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.assembly_abs
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api

public section

open CategoryTheory Limits
open scoped BigOperators

namespace HodgeAtoms

/-- The assembly for projections whose weights and substitution are given by formulas: the weight of
an exponent `(l, k)` is `wt l + k ε`, and the substitution is `l ↦ (sub1 l, sub2 l)`. -/
theorem completedFourierProjections_scalar_linear_assembly_fun
    {Λ J F F' F'' ι : Type} [AddCommGroup Λ] [LinearOrder J] [TopologicalSpace F]
    [TopologicalSpace F'] [TopologicalSpace F''] {K : ℕ} {rho : ℤ}
    {Ct QW : AddSubmonoid Λ} {wt : Λ →+ ℤ} {ε : ℤ}
    {sub1 : Λ →+ Λ} {sub2 : Λ →+ ℤ} {theta : J → ℤ} {deg : Fin K → ℕ} {Sgen qgen : Λ}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {carrier : ℤ → Submodule ℂ V} {levels : ∀ w, ℕ → Submodule ℂ (carrier w)}
    (hlevels : ∀ w, Antitone (levels w))
    (projT : ∀ w, (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim ≃ₗ[ℂ]
      fourierTargetPositivePiece F Λ J (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) theta w)
    (projB : ∀ w, (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim →ₗ[ℂ]
      fourierTargetPositivePiece F' Λ J (fun l => l.1 ∈ QW) (fun l => wt l.1 + l.2 * ε) theta w)
    (projZ : ∀ (a : ι) (w : ℤ), (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim →ₗ[ℂ]
      fourierTargetPositivePiece F'' Λ J (fun l => l.1 ∈ QW) (fun l => wt l.1 + l.2 * ε) theta (w - rho))
    (beta : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing F ℂ))
    (v : ∀ i, carrier (deg i))
    (ha0 : ∀ i, (projT (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
        (hlevels (deg i)) (v i))).val (0, 0) 0 = Polynomial.C (beta i))
    (hbeta : ∀ i n, n ≠ deg i → (beta i) n = 0)
    (e : Λ →+ ℝ) (he : ∀ l, l ∈ Ct → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ Ct ∧ e l < t}.Finite)
    (hsgen : Sgen ∈ Ct) (hqgen : qgen ∈ Ct) (hs0 : Sgen ≠ 0) (hq0 : qgen ≠ 0)
    (hlam : ∀ l, wt (sub1 l) + sub2 l * ε = wt l)
    (hE : ∀ (l : Λ) (B : ℤ), {d | d ∈ Ct ∧ wt d ≤ B ∧ l - sub1 d ∈ QW}.Finite)
    (hMA : ∀ (w : ℤ) (y : carrier w) (k : ℕ), ∃ y' : carrier w, y - y' ∈ levels w k ∧
      ∃ c : Fin K → Λ → (J →₀ ℕ) → Polynomial ℂ,
        (∀ i, FourierChamberScalarWeight (Ct : Set Λ) wt theta (w - deg i) (c i)) ∧
        ∃ (cT cLa : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ),
          (∀ i, FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) (c i) (cT i) ∧
            FourierCoefficientReindex (fun l : Λ => (sub1 l, sub2 l)) (c i) (cLa i)) ∧
          (∃ value : Fin K → (Λ × ℤ) → (J →₀ ℕ) →
              Polynomial (OrdinaryCohomologyRing F ℂ),
            (∀ i, FourierChamberScalarAction theta (cT i)
              (projT (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
                (hlevels (deg i)) (v i))).val (value i)) ∧
            (projT w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y')).val =
              ∑ i, value i) ∧
          (∃ value : Fin K → (Λ × ℤ) → (J →₀ ℕ) →
              Polynomial (OrdinaryCohomologyRing F' ℂ),
            (∀ i, FourierChamberScalarAction theta (cLa i)
              (projB (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
                (hlevels (deg i)) (v i))).val (value i)) ∧
            (projB w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y')).val =
              ∑ i, value i) ∧
          ∀ a : ι, ∃ value : Fin K → (Λ × ℤ) → (J →₀ ℕ) →
              Polynomial (OrdinaryCohomologyRing F'' ℂ),
            (∀ i, FourierChamberScalarAction theta (cLa i)
              (projZ a (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
                (hlevels (deg i)) (v i))).val (value i)) ∧
            (projZ a w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y')).val =
              ∑ i, value i)
    (hdetect : ∀ (w : ℤ) (n : ℕ)
        (t : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
          (levels w) (hlevels w)).lim) (y : carrier w),
        TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w) (levels w) (hlevels w) n y =
            (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
              (levels w) (hlevels w)).limπ n t ↔
          ∀ (l' : Λ) (m' : J →₀ ℕ),
            (∀ i j : ℕ, n ≤ i + j → l' - (i • Sgen + j • qgen) ∉ Ct) →
            (projT w t).val (l', 0) m' =
              (projT w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y)).val
                (l', 0) m')
    (hcontB : ∀ (w : ℤ) (n : ℕ)
        (t : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
          (levels w) (hlevels w)).lim),
        ∃ y : carrier w,
          TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w) (levels w) (hlevels w) n y =
              (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
                (levels w) (hlevels w)).limπ n t ∧
          ∀ (l : Λ) (m : J →₀ ℕ),
            (∀ u ∈ levels w n, ∀ κ : ℤ,
              (projB w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) u)).val
                (l, κ) m = 0) →
            ∀ κ : ℤ,
              (projB w t).val (l, κ) m =
                (projB w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y)).val
                  (l, κ) m)
    (hcontZ : ∀ (a : ι) (w : ℤ) (n : ℕ)
        (t : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
          (levels w) (hlevels w)).lim),
        ∃ y : carrier w,
          TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w) (levels w) (hlevels w) n y =
              (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
                (levels w) (hlevels w)).limπ n t ∧
          ∀ (l : Λ) (m : J →₀ ℕ),
            (∀ u ∈ levels w n, ∀ κ : ℤ,
              (projZ a w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) u)).val
                (l, κ) m = 0) →
            ∀ κ : ℤ,
              (projZ a w t).val (l, κ) m =
                (projZ a w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y)).val
                  (l, κ) m)
    (energy : QW →+ ℝ) (low : ℕ → (J →₀ ℕ) → Prop)
    (hcutchoice : ∀ (l : QW) (m : J →₀ ℕ), ∃ cut : ℕ, energy l < (cut : ℝ) ∧ low cut m)
    (hcut : ∀ (w : ℤ) (cut : ℕ), ∃ k : ℕ, ∀ v : carrier w, v ∈ levels w k →
      (∀ l ∈ Ct, e l < (cut : ℝ) → ∀ m : J →₀ ℕ, low cut m →
        (projT w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) v)).val (l, 0) m = 0) ∧
      (∀ l : QW, energy l < (cut : ℝ) → ∀ m : J →₀ ℕ, low cut m → ∀ t : ℤ,
        (projB w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) v)).val
          (l.val, t) m = 0 ∧
        ∀ j, (projZ j w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) v)).val
          (l.val, t) m = 0))
    (u : ℤ) (c : Λ → (J →₀ ℕ) → Polynomial ℂ)
    (hc : FourierChamberScalarWeight (Ct : Set Λ) wt theta u c) :
    ∃ cT cLa : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) c cT ∧
      FourierCoefficientReindex (fun l : Λ => (sub1 l, sub2 l)) c cLa ∧
      ∀ (w : ℤ) (vv : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
          (levels w) (hlevels w)).lim),
        ∃ cv : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier (u + w))
          (levels (u + w)) (hlevels (u + w))).lim,
          FourierChamberScalarAction theta cT (projT w vv).val (projT (u + w) cv).val ∧
          FourierChamberScalarAction theta cLa (projB w vv).val
            (projB (u + w) cv).val ∧
          ∀ j, FourierChamberScalarAction theta cLa (projZ j w vv).val
            (projZ j (u + w) cv).val := by
  let weight' : (Λ × ℤ) →+ ℤ :=
    { toFun := fun l => wt l.1 + l.2 * ε
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        ring }
  refine completedFourierProjections_scalar_linear_assembly_abs (weight' := weight')
    (lam := sub1.prod sub2) hlevels projT projB projZ beta v ha0 hbeta e he hfin hsgen hqgen hs0 hq0
    hlam hE hMA hdetect hcontB hcontZ energy low hcutchoice ?_ ?_ ?_ ?_ u c hc
  · intro w cut
    obtain ⟨k, hk⟩ := hcut w cut
    exact ⟨k, fun v hv l hl m hlow κ => ((hk v hv).2 l hl m hlow κ).1⟩
  · intro a w cut
    obtain ⟨k, hk⟩ := hcut w cut
    exact ⟨k, fun v hv l hl m hlow κ => ((hk v hv).2 l hl m hlow κ).2 a⟩
  · intro w t l κ m hl
    exact (mem_fourierTargetPositivePiece_iff.mp (projB w t).2).1 (l, κ) m (Or.inl hl)
  · intro a w t l κ m hl
    exact (mem_fourierTargetPositivePiece_iff.mp (projZ a w t).2).1 (l, κ) m (Or.inl hl)

end HodgeAtoms
