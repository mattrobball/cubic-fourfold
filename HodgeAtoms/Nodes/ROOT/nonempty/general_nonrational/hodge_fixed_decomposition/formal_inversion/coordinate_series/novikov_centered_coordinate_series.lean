module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.matrix_lifting

public section

namespace HodgeAtoms

/-- Realize a coefficient array over a Novikov ring and lift invertibility of its
reduced linear part to the centered series. -/
@[blueprint "novikov_centered_coordinate_series"]
theorem novikov_centered_coordinate_series
    {R C U V : Type} [CommRing R] [AddCommMonoid C] [Fintype U] [Fintype V]
    (wt : C →+ ℝ) (hwt_pos : ∀ q : C, q ≠ 0 → 0 < wt q)
    (hwt_fin : ∀ r : ℝ, {q : C | wt q ≤ r}.Finite)
    (c : V → (U →₀ ℕ) → C → R)
    (h : Function.Bijective (fun v : U → R => fun i : V =>
      ∑ α : U, c i (Finsupp.single α 1) 0 * v α)) :
    let B := TauCeti.NovikovSeries R C wt
    ∃ f : V → MvPowerSeries U B,
      (∀ i I q, (MvPowerSeries.coeff I (f i)).coeff q = c i I q) ∧
      Function.Bijective (fun v : U → R => fun i : V =>
        ∑ α : U, (MvPowerSeries.coeff (Finsupp.single α 1) (f i)).coeff 0 * v α) ∧
      (∀ i, MvPowerSeries.constantCoeff
        (f i - MvPowerSeries.C (MvPowerSeries.constantCoeff (f i))) = 0) ∧
      Function.Bijective (fun v : U → B => fun i : V =>
        ∑ α : U, MvPowerSeries.coeff (Finsupp.single α 1)
          (f i - MvPowerSeries.C (MvPowerSeries.constantCoeff (f i))) * v α) := by
  classical
  let f : V → MvPowerSeries U (TauCeti.NovikovSeries R C wt) :=
    fun i I => ⟨c i I, fun r => (hwt_fin r).subset fun _ hq => hq.2.le⟩
  have hf : ∀ i I q, (MvPowerSeries.coeff I (f i)).coeff q = c i I q := by
    intro i I q
    rw [MvPowerSeries.coeff_apply]
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · simpa only [hf] using h
  · intro i
    rw [map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  · have hc (i : V) (α : U) : MvPowerSeries.coeff (Finsupp.single α 1)
        (f i - MvPowerSeries.C (MvPowerSeries.constantCoeff (f i))) =
        MvPowerSeries.coeff (Finsupp.single α 1) (f i) := by
      rw [map_sub, MvPowerSeries.coeff_C, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero),
        sub_zero]
    refine novikov_mulVec_bijective_of_coeffZero_bijective wt hwt_pos
      (Matrix.of fun (i : V) (α : U) => MvPowerSeries.coeff (Finsupp.single α 1)
        (f i - MvPowerSeries.C (MvPowerSeries.constantCoeff (f i)))) ?_
    simpa only [Matrix.of_apply, hc, hf] using h

end HodgeAtoms
