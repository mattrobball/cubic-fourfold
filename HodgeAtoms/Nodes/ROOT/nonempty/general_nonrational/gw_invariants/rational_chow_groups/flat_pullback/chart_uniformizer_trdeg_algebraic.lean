module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

public noncomputable section

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Pure algebra step: if `F` and `L` are algebras over a field `K`, with `L` an algebra
over `F` compatible with the `K`-algebra structures, the transcendence degree of `F`
over `K` is finite, and the transcendence degree of `L` over `K` is at most that of
`F`, then every element of `L` is algebraic over `F`. -/
@[blueprint "flat_pullback_chart_uniformizer_trdeg_algebraic"]
theorem algebraic_of_trdeg_le {K F L : Type u} [Field K] [CommRing F] [NoZeroDivisors F]
    [Nontrivial F] [Field L] [Algebra K F] [Algebra K L] [Algebra F L]
    [FaithfulSMul K F] [FaithfulSMul K L]
    [IsScalarTower K F L]
    (hfin : Algebra.trdeg K F < Cardinal.aleph0)
    (hle : Algebra.trdeg K L ≤ Algebra.trdeg K F) (x : L) : IsAlgebraic F x := by
  by_cases hinj : Function.Injective (algebraMap F L)
  swap
  · -- If `algebraMap F L` is not injective, a nonzero kernel element gives a
    -- nonzero constant polynomial vanishing at every `x`.
    rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    refine ⟨Polynomial.C (a - b), ?_, ?_⟩
    · exact Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hne)
    · simp [hab]
  have : FaithfulSMul F L :=
    (faithfulSMul_iff_algebraMap_injective F L).mpr hinj
  have hadd : Algebra.trdeg K F + Algebra.trdeg F L = Algebra.trdeg K L :=
    trdeg_add_eq K F
  have hle' : Algebra.trdeg K F + Algebra.trdeg F L ≤ Algebra.trdeg K F := hadd ▸ hle
  have hzero : Algebra.trdeg F L = 0 := by
    by_contra hb
    have hlt : Algebra.trdeg K F < Algebra.trdeg K F + Algebra.trdeg F L := by
      have hpos : (0 : Cardinal) < Algebra.trdeg F L := pos_iff_ne_zero.mpr hb
      have h := (Cardinal.add_lt_add_iff_of_left_lt_aleph0 hfin).mpr hpos
      simpa using h
    exact absurd hle' (not_le_of_gt hlt)
  exact (trdeg_eq_zero_iff.mp hzero).isAlgebraic x

end HodgeAtoms.Stack.IntegralSubstack
