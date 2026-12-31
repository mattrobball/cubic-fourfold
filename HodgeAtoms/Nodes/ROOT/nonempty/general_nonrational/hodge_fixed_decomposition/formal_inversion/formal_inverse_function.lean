module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.formal_inverse_function.right_inverse

public section

namespace HodgeAtoms

/-- Formal inverse function theorem for multivariate power series over a commutative ring: a
finite family of power series with zero constant terms whose linear part is bijective admits a
two-sided substitution inverse with zero constant terms. -/
@[blueprint "HodgeAtoms.mvPowerSeries_formalInverse"]
theorem mvPowerSeries_formalInverse {B : Type} [CommRing B] {σ τ : Type} [Fintype σ] [Fintype τ]
    (g : τ → MvPowerSeries σ B) (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0)
    (hlin : Function.Bijective (fun v : σ → B => fun i : τ =>
      ∑ α : σ, MvPowerSeries.coeff (Finsupp.single α 1) (g i) * v α)) :
    ∃ (hg : MvPowerSeries.HasSubst g) (inv : σ → MvPowerSeries τ B)
      (hinv : MvPowerSeries.HasSubst inv),
      (∀ α, MvPowerSeries.constantCoeff (inv α) = 0) ∧
      (MvPowerSeries.substAlgHom (R := B) hg).comp
        (MvPowerSeries.substAlgHom (R := B) hinv) = AlgHom.id B _ ∧
      (MvPowerSeries.substAlgHom (R := B) hinv).comp
        (MvPowerSeries.substAlgHom (R := B) hg) = AlgHom.id B _ := by
  obtain ⟨hg, inv, hinv, hinv0, hinvlin, hHG⟩ := mvPowerSeries_rightInverse g hg0 hlin
  obtain ⟨_hinv, k, hk, _hk0, _hklin, hKH⟩ := mvPowerSeries_rightInverse inv hinv0 hinvlin
  have hGK : MvPowerSeries.substAlgHom (R := B) hg = MvPowerSeries.substAlgHom (R := B) hk := by
    calc MvPowerSeries.substAlgHom (R := B) hg
        = ((MvPowerSeries.substAlgHom (R := B) hk).comp
            (MvPowerSeries.substAlgHom (R := B) hinv)).comp
              (MvPowerSeries.substAlgHom (R := B) hg) := by
          rw [hKH, AlgHom.id_comp]
      _ = (MvPowerSeries.substAlgHom (R := B) hk).comp
            ((MvPowerSeries.substAlgHom (R := B) hinv).comp
              (MvPowerSeries.substAlgHom (R := B) hg)) := by
          rw [AlgHom.comp_assoc]
      _ = MvPowerSeries.substAlgHom (R := B) hk := by
          rw [hHG, AlgHom.comp_id]
  refine ⟨hg, inv, hinv, hinv0, ?_, hHG⟩
  rw [hGK]
  exact hKH

end HodgeAtoms
