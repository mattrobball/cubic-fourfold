module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.sa
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.happ

public section

open CategoryTheory Limits
open scoped BigOperators

namespace HodgeAtoms

/-- Abstract final assembly: from the frame approximation, detection,
continuity and deep-level vanishing hypotheses over arbitrary tower data, the
chamber scalar conclusion for the blowup, base and centre projections. -/
@[blueprint "HodgeAtoms.completedFourierProjections_scalar_linear_assembly_abs"]
theorem completedFourierProjections_scalar_linear_assembly_abs
    {Λ J F F' F'' ι : Type} [AddCommGroup Λ] [LinearOrder J] [TopologicalSpace F]
    [TopologicalSpace F'] [TopologicalSpace F''] {K : ℕ} {rho : ℤ}
    {Ct QW : AddSubmonoid Λ} {wt : Λ →+ ℤ} {weight' : (Λ × ℤ) →+ ℤ}
    {lam : Λ →+ Λ × ℤ} {theta : J → ℤ} {deg : Fin K → ℕ} {Sgen qgen : Λ}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {carrier : ℤ → Submodule ℂ V} {levels : ∀ w, ℕ → Submodule ℂ (carrier w)}
    (hlevels : ∀ w, Antitone (levels w))
    (projT : ∀ w, (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim ≃ₗ[ℂ]
      fourierTargetPositivePiece F Λ J (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) theta w)
    (projB : ∀ w, (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim →ₗ[ℂ]
      fourierTargetPositivePiece F' Λ J (fun l => l.1 ∈ QW) weight' theta w)
    (projZ : ∀ (a : ι) (w : ℤ), (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim →ₗ[ℂ]
      fourierTargetPositivePiece F'' Λ J (fun l => l.1 ∈ QW) weight' theta (w - rho))
    (beta : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing F ℂ))
    (v : ∀ i, carrier (deg i))
    (ha0 : ∀ i, (projT (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
        (hlevels (deg i)) (v i))).val (0, 0) 0 = Polynomial.C (beta i))
    (hbeta : ∀ i n, n ≠ deg i → (beta i) n = 0)
    (e : Λ →+ ℝ) (he : ∀ l, l ∈ Ct → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ Ct ∧ e l < t}.Finite)
    (hsgen : Sgen ∈ Ct) (hqgen : qgen ∈ Ct) (hs0 : Sgen ≠ 0) (hq0 : qgen ≠ 0)
    (hlam : ∀ l, weight' (lam l) = wt l)
    (hE : ∀ (l : Λ) (B : ℤ), {d | d ∈ Ct ∧ wt d ≤ B ∧ l - (lam d).1 ∈ QW}.Finite)
    (hMA : ∀ (w : ℤ) (y : carrier w) (k : ℕ), ∃ y' : carrier w, y - y' ∈ levels w k ∧
      ∃ c : Fin K → Λ → (J →₀ ℕ) → Polynomial ℂ,
        (∀ i, FourierChamberScalarWeight (Ct : Set Λ) wt theta (w - deg i) (c i)) ∧
        ∃ (cT cLa : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ),
          (∀ i, FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) (c i) (cT i) ∧
            FourierCoefficientReindex lam (c i) (cLa i)) ∧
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
    (hcutB : ∀ (w : ℤ) (cut : ℕ), ∃ k : ℕ, ∀ v ∈ levels w k, ∀ l : QW,
      energy l < (cut : ℝ) → ∀ (m : J →₀ ℕ), low cut m → ∀ κ : ℤ,
        (projB w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) v)).val
          (l.val, κ) m = 0)
    (hcutZ : ∀ (a : ι) (w : ℤ) (cut : ℕ), ∃ k : ℕ, ∀ v ∈ levels w k, ∀ l : QW,
      energy l < (cut : ℝ) → ∀ (m : J →₀ ℕ), low cut m → ∀ κ : ℤ,
        (projZ a w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) v)).val
          (l.val, κ) m = 0)
    (hsuppB : ∀ (w : ℤ)
      (t : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim) (l : Λ) (κ : ℤ) (m : J →₀ ℕ), l ∉ QW →
        (projB w t).val (l, κ) m = 0)
    (hsuppZ : ∀ (a : ι) (w : ℤ)
      (t : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim) (l : Λ) (κ : ℤ) (m : J →₀ ℕ), l ∉ QW →
        (projZ a w t).val (l, κ) m = 0)
    (u : ℤ) (c : Λ → (J →₀ ℕ) → Polynomial ℂ)
    (hc : FourierChamberScalarWeight (Ct : Set Λ) wt theta u c) :
    ∃ cT cLa : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) c cT ∧
      FourierCoefficientReindex lam c cLa ∧
      ∀ (w : ℤ) (vv : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
          (levels w) (hlevels w)).lim),
        ∃ cv : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier (u + w))
          (levels (u + w)) (hlevels (u + w))).lim,
          FourierChamberScalarAction theta cT (projT w vv).val (projT (u + w) cv).val ∧
          FourierChamberScalarAction theta cLa (projB w vv).val
            (projB (u + w) cv).val ∧
          ∀ j, FourierChamberScalarAction theta cLa (projZ j w vv).val
            (projZ j (u + w) cv).val := by
  have hvanB : ∀ (w : ℤ) (l : Λ) (m : J →₀ ℕ), ∃ kc : ℕ,
      ∀ u ∈ levels w kc, ∀ κ : ℤ,
        (projB w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) u)).val
          (l, κ) m = 0 := by
    intro w l m
    by_cases hlQ : l ∈ QW
    · obtain ⟨cut, henergy, hlow⟩ := hcutchoice ⟨l, hlQ⟩ m
      obtain ⟨kc, hkc⟩ := hcutB w cut
      exact ⟨kc, fun u hu κ => hkc u hu ⟨l, hlQ⟩ henergy m hlow κ⟩
    · exact ⟨0, fun u _ κ => hsuppB w _ l κ m hlQ⟩
  have hvanZ : ∀ (a : ι) (w : ℤ) (l : Λ) (m : J →₀ ℕ), ∃ kc : ℕ,
      ∀ u ∈ levels w kc, ∀ κ : ℤ,
        (projZ a w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) u)).val
          (l, κ) m = 0 := by
    intro a w l m
    by_cases hlQ : l ∈ QW
    · obtain ⟨cut, henergy, hlow⟩ := hcutchoice ⟨l, hlQ⟩ m
      obtain ⟨kc, hkc⟩ := hcutZ a w cut
      exact ⟨kc, fun u hu κ => hkc u hu ⟨l, hlQ⟩ henergy m hlow κ⟩
    · exact ⟨0, fun u _ κ => hsuppZ a w _ l κ m hlQ⟩
  have happB0 := completedFourierProjections_scalar_linear_happB hlevels projT projB v
    (fun w y k => by
      obtain ⟨y', hy', c, hcwt, cT, cLa, hrec, hT, hB, -⟩ := hMA w y k
      exact ⟨y', hy', c, hcwt, cT, cLa, hrec, hT, hB⟩)
    hdetect hcontB hvanB
  have happZ := completedFourierProjections_scalar_linear_happZ hlevels projT projZ v
    (fun w y k => by
      obtain ⟨y', hy', c, hcwt, cT, cLa, hrec, hT, -, hZ⟩ := hMA w y k
      exact ⟨y', hy', c, hcwt, cT, cLa, hrec, hT, hZ⟩)
    hdetect hcontZ hvanZ
  exact completedFourierProjections_scalar_linear_sa Ct QW wt weight' lam theta e he hfin
    Sgen qgen hsgen hqgen hs0 hq0 hlam hE beta deg hbeta projT projB projZ
    (fun i => projT (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
      (hlevels (deg i)) (v i))) ha0
    (fun i => projB (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
      (hlevels (deg i)) (v i)))
    (fun j i => projZ j (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
      (hlevels (deg i)) (v i)))
    happB0 happZ u c hc

/-- The substitution weight identity, arithmetically: the weight of a
substituted exponent plus its second-coordinate contribution is the weight of
the original exponent, given the weight formula and the substitution
components. -/
@[blueprint "HodgeAtoms.scalarLinear_hlam_abs"]
theorem scalarLinear_hlam_abs {N1 : Type} [AddCommGroup N1] {D : N1 →+ ℤ} {r s : ℤ}
    (hsval : s * (if Even r then -2 else -1) = -2 * r + 2)
    {wt : (N1 × (Fin 3 → ℤ)) →+ ℤ}
    (hwt : ∀ x, wt x = 2 * D x.1 + 4 * x.2 0 + 2 * r * x.2 1 + 2 * x.2 2)
    {sub1 : (N1 × (Fin 3 → ℤ)) →+ (N1 × (Fin 3 → ℤ))}
    {sub2 : (N1 × (Fin 3 → ℤ)) →+ ℤ}
    (hsub1_1 : ∀ l, (sub1 l).1 = l.1) (hsub1_20 : ∀ l, (sub1 l).2 0 = l.2 0)
    (hsub1_21 : ∀ l, (sub1 l).2 1 = l.2 1 + l.2 2) (hsub1_22 : ∀ l, (sub1 l).2 2 = 0)
    (hsub2 : ∀ l, sub2 l = s * l.2 2) (l : N1 × (Fin 3 → ℤ)) :
    wt (sub1 l) + sub2 l * (if Even r then -2 else -1) = wt l := by
  rw [hwt (sub1 l), hwt l, hsub2, hsub1_1, hsub1_20, hsub1_21, hsub1_22]
  have hmul := congrArg (fun t : ℤ => t * l.2 2) hsval
  linarith

end HodgeAtoms