module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

public section

open CategoryTheory Limits
open scoped BigOperators

namespace HodgeAtoms

/-- Approximation for the base projection: every limit element agrees, at deep
chamber exponents and at the chosen base exponent, with the embedded
approximation supplied by the frame approximation hypothesis, provided deep
filtration elements vanish at that base exponent. -/
@[blueprint "HodgeAtoms.completedFourierProjections_scalar_linear_happB"]
theorem completedFourierProjections_scalar_linear_happB
    {Λ J F F' : Type} [AddCommGroup Λ] [LinearOrder J] [TopologicalSpace F] [TopologicalSpace F']
    {K : ℕ} {Ct QW : AddSubmonoid Λ} {wt : Λ →+ ℤ} {weight' : (Λ × ℤ) →+ ℤ}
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
    (v : ∀ i, carrier (deg i))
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
              ∑ i, value i))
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
    (hvanB : ∀ (w : ℤ) (l : Λ) (m : J →₀ ℕ), ∃ kc : ℕ,
      ∀ u ∈ levels w kc, ∀ κ : ℤ,
        (projB w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) u)).val
          (l, κ) m = 0) :
    ∀ (w : ℤ) (x : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim) (l : Λ) (m : J →₀ ℕ) (k₀ : ℕ),
      ∃ k, k₀ ≤ k ∧
        ∃ (y : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
            (levels w) (hlevels w)).lim)
          (c : Fin K → Λ → (J →₀ ℕ) → Polynomial ℂ)
          (value : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
          (value' : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ)),
          (∀ i, FourierChamberScalarWeight (Ct : Set Λ) wt theta (w - deg i) (c i) ∧
            (∃ scalar : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
              FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) (c i) scalar ∧
              FourierChamberScalarAction theta scalar
                (projT (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
                  (hlevels (deg i)) (v i))).val (value i)) ∧
            ∃ scalar : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
              FourierCoefficientReindex lam (c i) scalar ∧
              FourierChamberScalarAction theta scalar
                (projB (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
                  (hlevels (deg i)) (v i))).val (value' i)) ∧
            (projT w y).val = ∑ i, value i ∧ (projB w y).val = ∑ i, value' i ∧
            (∀ (l' : Λ) (m' : J →₀ ℕ),
              (∀ i j : ℕ, k ≤ i + j → l' - (i • Sgen + j • qgen) ∉ Ct) →
              (projT w x).val (l', 0) m' = (projT w y).val (l', 0) m') ∧
            ∀ κ : ℤ, (projB w x).val (l, κ) m = (projB w y).val (l, κ) m := by
  intro w x l m k₀
  obtain ⟨kcut, hkcut⟩ := hvanB w l m
  obtain ⟨y0, hy0π, hy0B⟩ := hcontB w (max k₀ kcut) x
  obtain ⟨y', hy', c, hcwt, cT, cLa, hrec, hT, hB⟩ := hMA w y0 (max k₀ kcut)
  obtain ⟨valueT, hactT, hsumT⟩ := hT
  obtain ⟨valueB, hactB, hsumB⟩ := hB
  have hsidek : ∀ u ∈ levels w (max k₀ kcut), ∀ κ : ℤ,
      (projB w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) u)).val
        (l, κ) m = 0 := by
    intro u hu κ
    have hu' : u ∈ levels w kcut := hlevels w (Nat.le_max_right _ _) hu
    exact hkcut u hu' κ
  refine ⟨max k₀ kcut, Nat.le_max_left _ _,
    TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y', c, valueT, valueB,
    fun i => ⟨hcwt i, ⟨cT i, (hrec i).1, hactT i⟩, ⟨cLa i, (hrec i).2, hactB i⟩⟩,
    hsumT, hsumB, ?_, ?_⟩
  · intro l' m' hdeep
    have hπdiff : TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w)
        (levels w) (hlevels w) (max k₀ kcut) (y0 - y') = 0 :=
      (TauCeti.ModuleTower.quotientsπ_eq_zero_iff (levels w) (hlevels w)).2 hy'
    have hπeq : TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w)
          (levels w) (hlevels w) (max k₀ kcut) y0 =
        TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w)
          (levels w) (hlevels w) (max k₀ kcut) y' := by
      rw [map_sub] at hπdiff
      exact sub_eq_zero.mp hπdiff
    have hπy : TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w)
          (levels w) (hlevels w) (max k₀ kcut) y' =
        (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
          (levels w) (hlevels w)).limπ (max k₀ kcut) x := hπeq.symm.trans hy0π
    exact (hdetect w (max k₀ kcut) x y').mp hπy l' m' hdeep
  · intro κ
    have h1 := hy0B l m hsidek κ
    have hsub : (projB w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w)
        (y0 - y'))).val (l, κ) m = 0 := hsidek (y0 - y') hy' κ
    have hemb : TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) (y0 - y') =
        TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y0 -
          TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y' := map_sub _ _ _
    rw [hemb, map_sub] at hsub
    simp only [Submodule.coe_sub, Pi.sub_apply] at hsub
    exact h1.trans (sub_eq_zero.mp hsub)

/-- Approximation for a centre projection: every limit element agrees, at deep
chamber exponents and at the chosen centre exponent, with the embedded
approximation supplied by the frame approximation hypothesis, provided deep
filtration elements vanish at that centre exponent. -/
@[blueprint "HodgeAtoms.completedFourierProjections_scalar_linear_happZ"]
theorem completedFourierProjections_scalar_linear_happZ
    {Λ J F F' ι : Type} [AddCommGroup Λ] [LinearOrder J] [TopologicalSpace F]
    [TopologicalSpace F'] {K : ℕ} {rho : ℤ} {Ct QW : AddSubmonoid Λ} {wt : Λ →+ ℤ}
    {weight' : (Λ × ℤ) →+ ℤ} {lam : Λ →+ Λ × ℤ} {theta : J → ℤ} {deg : Fin K → ℕ}
    {Sgen qgen : Λ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {carrier : ℤ → Submodule ℂ V} {levels : ∀ w, ℕ → Submodule ℂ (carrier w)}
    (hlevels : ∀ w, Antitone (levels w))
    (projT : ∀ w, (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim ≃ₗ[ℂ]
      fourierTargetPositivePiece F Λ J (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) theta w)
    (projZ : ∀ (a : ι) (w : ℤ), (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim →ₗ[ℂ]
      fourierTargetPositivePiece F' Λ J (fun l => l.1 ∈ QW) weight' theta (w - rho))
    (v : ∀ i, carrier (deg i))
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
          ∀ a : ι, ∃ value : Fin K → (Λ × ℤ) → (J →₀ ℕ) →
              Polynomial (OrdinaryCohomologyRing F' ℂ),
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
    (hvanZ : ∀ (a : ι) (w : ℤ) (l : Λ) (m : J →₀ ℕ), ∃ kc : ℕ,
      ∀ u ∈ levels w kc, ∀ κ : ℤ,
        (projZ a w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) u)).val
          (l, κ) m = 0) :
    ∀ (a : ι) (w : ℤ) (x : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
        (levels w) (hlevels w)).lim) (l : Λ) (m : J →₀ ℕ) (k₀ : ℕ),
      ∃ k, k₀ ≤ k ∧
        ∃ (y : (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
            (levels w) (hlevels w)).lim)
          (c : Fin K → Λ → (J →₀ ℕ) → Polynomial ℂ)
          (value : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
          (value' : Fin K → (Λ × ℤ) → (J →₀ ℕ) →
            Polynomial (OrdinaryCohomologyRing F' ℂ)),
          (∀ i, FourierChamberScalarWeight (Ct : Set Λ) wt theta (w - deg i) (c i) ∧
            (∃ scalar : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
              FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) (c i) scalar ∧
              FourierChamberScalarAction theta scalar
                (projT (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
                  (hlevels (deg i)) (v i))).val (value i)) ∧
            ∃ scalar : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
              FourierCoefficientReindex lam (c i) scalar ∧
              FourierChamberScalarAction theta scalar
                (projZ a (deg i) (TauCeti.ModuleTower.toLimQuotients (levels (deg i))
                  (hlevels (deg i)) (v i))).val (value' i)) ∧
            (projT w y).val = ∑ i, value i ∧ (projZ a w y).val = ∑ i, value' i ∧
            (∀ (l' : Λ) (m' : J →₀ ℕ),
              (∀ i j : ℕ, k ≤ i + j → l' - (i • Sgen + j • qgen) ∉ Ct) →
              (projT w x).val (l', 0) m' = (projT w y).val (l', 0) m') ∧
            ∀ κ : ℤ, (projZ a w x).val (l, κ) m = (projZ a w y).val (l, κ) m := by
  intro a w x l m k₀
  obtain ⟨kcut, hkcut⟩ := hvanZ a w l m
  obtain ⟨y0, hy0π, hy0Z⟩ := hcontZ a w (max k₀ kcut) x
  obtain ⟨y', hy', c, hcwt, cT, cLa, hrec, hT, hZ⟩ := hMA w y0 (max k₀ kcut)
  obtain ⟨valueT, hactT, hsumT⟩ := hT
  obtain ⟨valueZ, hactZ, hsumZ⟩ := hZ a
  have hsidek : ∀ u ∈ levels w (max k₀ kcut), ∀ κ : ℤ,
      (projZ a w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) u)).val
        (l, κ) m = 0 := by
    intro u hu κ
    have hu' : u ∈ levels w kcut := hlevels w (Nat.le_max_right _ _) hu
    exact hkcut u hu' κ
  refine ⟨max k₀ kcut, Nat.le_max_left _ _,
    TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y', c, valueT, valueZ,
    fun i => ⟨hcwt i, ⟨cT i, (hrec i).1, hactT i⟩, ⟨cLa i, (hrec i).2, hactZ i⟩⟩,
    hsumT, hsumZ, ?_, ?_⟩
  · intro l' m' hdeep
    have hπdiff : TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w)
        (levels w) (hlevels w) (max k₀ kcut) (y0 - y') = 0 :=
      (TauCeti.ModuleTower.quotientsπ_eq_zero_iff (levels w) (hlevels w)).2 hy'
    have hπeq : TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w)
          (levels w) (hlevels w) (max k₀ kcut) y0 =
        TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w)
          (levels w) (hlevels w) (max k₀ kcut) y' := by
      rw [map_sub] at hπdiff
      exact sub_eq_zero.mp hπdiff
    have hπy : TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := carrier w)
          (levels w) (hlevels w) (max k₀ kcut) y' =
        (TauCeti.ModuleTower.quotients (R := ℂ) (M := carrier w)
          (levels w) (hlevels w)).limπ (max k₀ kcut) x := hπeq.symm.trans hy0π
    exact (hdetect w (max k₀ kcut) x y').mp hπy l' m' hdeep
  · intro κ
    have h1 := hy0Z l m hsidek κ
    have hsub : (projZ a w (TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w)
        (y0 - y'))).val (l, κ) m = 0 := hsidek (y0 - y') hy' κ
    have hemb : TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) (y0 - y') =
        TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y0 -
          TauCeti.ModuleTower.toLimQuotients (levels w) (hlevels w) y' := map_sub _ _ _
    rw [hemb, map_sub] at hsub
    simp only [Submodule.coe_sub, Pi.sub_apply] at hsub
    exact h1.trans (sub_eq_zero.mp hsub)

end HodgeAtoms
