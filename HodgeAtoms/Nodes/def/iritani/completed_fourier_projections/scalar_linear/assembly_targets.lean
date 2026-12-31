module

public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.assembly_frame

public section

open CategoryTheory Limits
open scoped BigOperators

namespace HodgeAtoms

/-- The scalar linearity of the completed projections, for target pieces given by name together
with the equations that identify them. The order on the bulk indices is a named argument: no
hypothesis determines it, so the use site has to supply it. -/
theorem completedFourierProjections_scalar_linear_assembly_targets
    {Λ J F F' F'' : Type} {_ : AddCommGroup Λ} {instJ : LinearOrder J} {_ : TopologicalSpace F}
    {_ : TopologicalSpace F'} {_ : TopologicalSpace F''} {r : ℕ}
    {Ct QW : AddSubmonoid Λ} {wt : Λ →+ ℤ} {ε : ℤ}
    {sub1 : Λ →+ Λ} {sub2 : Λ →+ ℤ} {theta : J → ℤ} {Sgen qgen : Λ}
    {V : Type} {_ : AddCommGroup V} {_ : Module ℂ V}
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)}
    {XT : ℤ → Submodule ℂ ((Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))}
    {XB : ℤ → Submodule ℂ ((Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ))}
    {ZB : ℤ → Submodule ℂ ((Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F'' ℂ))}
    (hXT : XT = fourierTargetPositivePiece F Λ J (fun l => l.1 ∈ Ct ∧ l.2 = 0)
      (fun l => wt l.1) theta)
    (hXB : XB = fourierTargetPositivePiece F' Λ J (fun l => l.1 ∈ QW)
      (fun l => wt l.1 + l.2 * ε) theta)
    (hZB : ZB = fourierTargetPositivePiece F'' Λ J (fun l => l.1 ∈ QW)
      (fun l => wt l.1 + l.2 * ε) theta)
    (maps : FourierProjectionMaps G XT XB ZB r)
    (hframe : ∃ (K : ℕ) (beta : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing F ℂ))
      (deg : Fin K → ℕ) (v : ∀ i, G.1 (deg i)),
      (∀ i, (maps.blowup (deg i) (TauCeti.ModuleTower.toLimQuotients (G.2.1 (deg i))
        (G.2.2 (deg i)) (v i))).val (0, 0) 0 = Polynomial.C (beta i)) ∧
      (∀ i n, n ≠ deg i → (beta i) n = 0) ∧
      ∀ (w : ℤ) (y : G.1 w) (k : ℕ), ∃ y' : G.1 w, y - y' ∈ G.2.1 w k ∧
      ∃ c : Fin K → Λ → (J →₀ ℕ) → Polynomial ℂ,
        (∀ i, FourierChamberScalarWeight (Ct : Set Λ) wt theta (w - deg i) (c i)) ∧
        ∃ (cT cLa : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ),
          (∀ i, FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) (c i) (cT i) ∧
            FourierCoefficientReindex (fun l : Λ => (sub1 l, sub2 l)) (c i) (cLa i)) ∧
          (∃ value : Fin K → (Λ × ℤ) → (J →₀ ℕ) →
              Polynomial (OrdinaryCohomologyRing F ℂ),
            (∀ i, FourierChamberScalarAction theta (cT i)
              (maps.blowup (deg i) (TauCeti.ModuleTower.toLimQuotients (G.2.1 (deg i))
                (G.2.2 (deg i)) (v i))).val (value i)) ∧
            (maps.blowup w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) y')).val =
              ∑ i, value i) ∧
          (∃ value : Fin K → (Λ × ℤ) → (J →₀ ℕ) →
              Polynomial (OrdinaryCohomologyRing F' ℂ),
            (∀ i, FourierChamberScalarAction theta (cLa i)
              (maps.base (deg i) (TauCeti.ModuleTower.toLimQuotients (G.2.1 (deg i))
                (G.2.2 (deg i)) (v i))).val (value i)) ∧
            (maps.base w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) y')).val =
              ∑ i, value i) ∧
          ∀ a : Fin (r - 1), ∃ value : Fin K → (Λ × ℤ) → (J →₀ ℕ) →
              Polynomial (OrdinaryCohomologyRing F'' ℂ),
            (∀ i, FourierChamberScalarAction theta (cLa i)
              (maps.center a (deg i) (TauCeti.ModuleTower.toLimQuotients (G.2.1 (deg i))
                (G.2.2 (deg i)) (v i))).val (value i)) ∧
            (maps.center a w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) y')).val =
              ∑ i, value i)
    (henergy : ∃ e : Λ →+ ℝ, (∀ l ∈ Ct, l ≠ 0 → 0 < e l) ∧
      ∀ t : ℝ, {l | l ∈ Ct ∧ e l < t}.Finite)
    (hsgen : Sgen ∈ Ct) (hqgen : qgen ∈ Ct) (hs0 : Sgen ≠ 0) (hq0 : qgen ≠ 0)
    (hlam : ∀ l, wt (sub1 l) + sub2 l * ε = wt l)
    (hE : ∀ (l : Λ) (B : ℤ), {d | d ∈ Ct ∧ wt d ≤ B ∧ l - sub1 d ∈ QW}.Finite)
    (hdetect : ∀ (w : ℤ) (n : ℕ)
        (t : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w)
          (G.2.1 w) (G.2.2 w)).lim) (y : G.1 w),
        TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n y =
            (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w)
              (G.2.1 w) (G.2.2 w)).limπ n t ↔
          ∀ (l' : Λ) (m' : J →₀ ℕ),
            (∀ i j : ℕ, n ≤ i + j → l' - (i • Sgen + j • qgen) ∉ Ct) →
            (maps.blowup w t).val (l', 0) m' =
              (maps.blowup w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) y)).val
                (l', 0) m')
    (hcontB : ∀ (w : ℤ) (n : ℕ)
        (t : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w)
          (G.2.1 w) (G.2.2 w)).lim),
        ∃ y : G.1 w,
          TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n y =
              (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w)
                (G.2.1 w) (G.2.2 w)).limπ n t ∧
          ∀ (l : Λ) (m : J →₀ ℕ),
            (∀ u ∈ G.2.1 w n, ∀ κ : ℤ,
              (maps.base w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) u)).val
                (l, κ) m = 0) →
            ∀ κ : ℤ,
              (maps.base w t).val (l, κ) m =
                (maps.base w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) y)).val
                  (l, κ) m)
    (hcontZ : ∀ (a : Fin (r - 1)) (w : ℤ) (n : ℕ)
        (t : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w)
          (G.2.1 w) (G.2.2 w)).lim),
        ∃ y : G.1 w,
          TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n y =
              (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w)
                (G.2.1 w) (G.2.2 w)).limπ n t ∧
          ∀ (l : Λ) (m : J →₀ ℕ),
            (∀ u ∈ G.2.1 w n, ∀ κ : ℤ,
              (maps.center a w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) u)).val
                (l, κ) m = 0) →
            ∀ κ : ℤ,
              (maps.center a w t).val (l, κ) m =
                (maps.center a w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) y)).val
                  (l, κ) m)
    (energy : QW →+ ℝ) (low : ℕ → (J →₀ ℕ) → Prop)
    (hcutchoice : ∀ (l : QW) (m : J →₀ ℕ), ∃ cut : ℕ, energy l < (cut : ℝ) ∧ low cut m)
    (hcut : ∀ e : Λ →+ ℝ, (∀ l ∈ Ct, l ≠ 0 → 0 < e l) →
      (∀ t : ℝ, {l | l ∈ Ct ∧ e l < t}.Finite) →
      ∀ (w : ℤ) (cut : ℕ), ∃ k : ℕ, ∀ v : G.1 w, v ∈ G.2.1 w k →
      (∀ l ∈ Ct, e l < (cut : ℝ) → ∀ m : J →₀ ℕ, low cut m →
        (maps.blowup w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) v)).val (l, 0) m = 0) ∧
      (∀ l : QW, energy l < (cut : ℝ) → ∀ m : J →₀ ℕ, low cut m → ∀ t : ℤ,
        (maps.base w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) v)).val
          (l.val, t) m = 0 ∧
        ∀ j, (maps.center j w (TauCeti.ModuleTower.toLimQuotients (G.2.1 w) (G.2.2 w) v)).val
          (l.val, t) m = 0))
    (u : ℤ) (c : Λ → (J →₀ ℕ) → Polynomial ℂ)
    (hc : FourierChamberScalarWeight (Ct : Set Λ) wt theta u c) :
    ∃ cT cLa : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) c cT ∧
      FourierCoefficientReindex (fun l : Λ => (sub1 l, sub2 l)) c cLa ∧
      ∀ (w : ℤ) (vv : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w)
          (G.2.1 w) (G.2.2 w)).lim),
        ∃ cv : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 (u + w))
          (G.2.1 (u + w)) (G.2.2 (u + w))).lim,
          FourierChamberScalarAction theta cT (maps.blowup w vv).val (maps.blowup (u + w) cv).val ∧
          FourierChamberScalarAction theta cLa (maps.base w vv).val
            (maps.base (u + w) cv).val ∧
          ∀ j, FourierChamberScalarAction theta cLa (maps.center j w vv).val
            (maps.center j (u + w) cv).val := by
  subst hXT hXB hZB
  exact completedFourierProjections_scalar_linear_assembly_frame maps hframe henergy hsgen hqgen hs0 hq0
    hlam hE hdetect hcontB hcontZ energy low hcutchoice hcut u c hc

end HodgeAtoms
