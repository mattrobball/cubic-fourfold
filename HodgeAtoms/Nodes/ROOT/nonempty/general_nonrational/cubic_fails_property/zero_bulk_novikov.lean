module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.zero_bulk_star
public import TauCeti.RingTheory.NovikovSeries.Functoriality
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

open Polynomial

namespace HodgeAtoms

/-- Let `C = Nov(ℂ⟦I⟧, M, e)` be a Novikov ring over a power series ring, and `q ∈ C` with
coefficient `1` at the class `ℓ` and bulk exponent `0`. Let `N` be a `5 × 5` matrix and `N'` a
`1 × 1` matrix over `C`. If at bulk exponent `0` the coefficients of `N` are those of three times
the zero-bulk matrix with entries `a q, b q`, those of `N'` vanish, and the characteristic
polynomial of `N'` divides the second derivative of that of `N`, then `2 a + b = 0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property.zero_bulk_novikov"]
theorem zero_bulk_novikov {I M : Type} [AddCommMonoid M] (e : M →+ ℝ) (ℓ : M)
    (q : TauCeti.NovikovSeries (MvPowerSeries I ℂ) M e)
    (hq : q.coeff ℓ 0 = 1) (a b : ℂ)
    (N : Matrix (Fin 5) (Fin 5) (TauCeti.NovikovSeries (MvPowerSeries I ℂ) M e))
    (N' : Matrix (Fin 1) (Fin 1) (TauCeti.NovikovSeries (MvPowerSeries I ℂ) M e))
    (hN : ∀ (l j : Fin 5) (β : M), (N l j).coeff β 0 =
      ((3 • Matrix.of ![![0, 0, a • q, 0, 0], ![1, 0, 0, b • q, 0],
        ![0, 1, 0, 0, a • q], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]]) l j).coeff β 0)
    (hN' : ∀ (l j : Fin 1) (β : M), (N' l j).coeff β 0 = 0)
    (hdvd : N'.charpoly ∣ (derivative (derivative N.charpoly)) ^ N'.charpoly.natDegree) :
    2 * a + b = 0 := by
  let π : TauCeti.NovikovSeries (MvPowerSeries I ℂ) M e →+* TauCeti.NovikovSeries ℂ M e :=
    TauCeti.NovikovSeries.mapRingHom (MvPowerSeries.constantCoeff (σ := I) (R := ℂ))
      (AddMonoidHom.id M) TauCeti.NovikovSeries.exists_period_rescale_id
  have hπ : ∀ x β, (π x).coeff β = x.coeff β 0 := by
    intro x β
    simp only [π]
    rw [TauCeti.NovikovSeries.mapRingHom_apply, TauCeti.NovikovSeries.coeff_map]
    simp only [AddMonoidHom.coe_id, Set.preimage_id, finsum_mem_singleton]
    rfl
  have hmap : N.map π = 3 • !![0, 0, π (a • q), 0, 0;
      1, 0, 0, π (b • q), 0;
      0, 1, 0, 0, π (a • q);
      0, 0, 1, 0, 0;
      0, 0, 0, 1, 0] := by
    refine Matrix.ext fun l j => TauCeti.NovikovSeries.ext fun β => ?_
    rw [Matrix.map_apply, hπ, hN l j β, ← hπ]
    congr 1
    have h3π : π 3 = 3 := map_ofNat π 3
    fin_cases l <;> fin_cases j <;>
      simp [Matrix.smul_apply, map_nsmul, Matrix.of_apply, h3π]
  have hN'0 : N'.map π = 0 :=
    Matrix.ext fun l j => TauCeti.NovikovSeries.ext fun β => by
      rw [Matrix.map_apply, hπ, hN']
      rfl
  have h54 := zero_bulk_star π (J := Fin 1) (by simp) N N' (π (a • q)) (π (b • q)) hmap hN'0 hdvd
  let ev : TauCeti.NovikovSeries ℂ M e →+ ℂ :=
    { toFun := fun s => s.coeff ℓ
      map_zero' := TauCeti.NovikovSeries.coeff_zero _
      map_add' := fun x y => TauCeti.NovikovSeries.coeff_add x y _ }
  have hev : ∀ c : ℂ, ev (π (c • q)) = c := by
    intro c
    change (π (c • q)).coeff ℓ = c
    rw [hπ, TauCeti.NovikovSeries.coeff_smul]
    change c • (q.coeff ℓ 0) = c
    rw [hq]
    simp
  have hfinal : ev (54 * (2 * π (a • q) + π (b • q))) = 54 * (2 * a + b) := by
    have hrw : (54 : TauCeti.NovikovSeries ℂ M e) * (2 * π (a • q) + π (b • q)) =
        (108 : ℕ) • π (a • q) + (54 : ℕ) • π (b • q) := by
      simp only [nsmul_eq_mul]
      push_cast
      ring
    rw [hrw, map_add, map_nsmul, map_nsmul, hev, hev]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [h54, map_zero] at hfinal
  exact (mul_eq_zero.mp hfinal.symm).resolve_left (by norm_num)

end HodgeAtoms
