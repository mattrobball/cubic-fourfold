module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.StalkEquiv
public import Oka.RenameIndex
public import Hironaka.Analytic.ConvSeries.Eval
import Hironaka.Analytic.ConvSeries.Banach
import Oka.LocalOkaRing

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped NNReal ENNReal Topology

namespace HodgeAtoms

/-- The stalk of complex affine `m`-space at a point is the ring of convergent power
series, via Taylor expansion at the point. -/
@[blueprint "oka_affine_stalk_conv"]
theorem okaAffineStalkConv (m : ℕ) (a : ULift (Fin m) → ℂ) :
    ∃ e : ((complexAffineSpace m).presheaf.stalk a) ≃+* Analytic.Conv ℂ m,
      ∀ (U : Opens (ULift (Fin m) → ℂ)) (ha : a ∈ U) (f : OkaRing U),
        (e ((complexAffineSpace m).presheaf.germ U a ha f) :
            MvPowerSeries (Fin m) ℂ)
          = MvPowerSeries.rename Equiv.ulift.toEmbedding
              (OkaRing.germ ha f : MvPowerSeries (ULift (Fin m)) ℂ) := by
  classical
  -- The convergent series are exactly the locally convergent series.
  have hbridge : ∀ P : MvPowerSeries (Fin m) ℂ,
      P.LocallyConvergent ↔ P ∈ Analytic.Conv ℂ m := by
    intro P
    constructor
    · intro hP
      obtain ⟨ρ, hρpos, hρ⟩ := hP.exists_summableAt_const
      have hterm : ∀ ν : Fin m →₀ ℕ,
          ‖P.term (fun _ => (ρ : ℂ)) ν‖
            = ‖MvPowerSeries.coeff ν P‖
              * (Analytic.monomialEval (fun _ => ρ.toNNReal) ν : ℝ) := by
        intro ν
        rw [MvPowerSeries.term, norm_mul, MvPowerSeries.norm_evalMonomial,
          Analytic.coe_monomialEval, Finsupp.prod_fintype]
        · congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [Complex.norm_real, Real.coe_toNNReal ρ hρpos.le, abs_of_pos hρpos]
        · intro i
          simp
      have hsumℝ : Summable fun ν : Fin m →₀ ℕ =>
          ‖MvPowerSeries.coeff ν P‖
            * (Analytic.monomialEval (fun _ => ρ.toNNReal) ν : ℝ) :=
        hρ.congr (fun ν => by rw [hterm ν])
      have hsum : Summable fun ν : Fin m →₀ ℕ =>
          ‖MvPowerSeries.coeff ν P‖₊
            * (Analytic.monomialEval (fun _ => ρ.toNNReal) ν : ℝ≥0) := by
        have hsumℝ' : Summable fun ν : Fin m →₀ ℕ =>
            ((‖MvPowerSeries.coeff ν P‖₊
              * Analytic.monomialEval (fun _ => ρ.toNNReal) ν : ℝ≥0) : ℝ) := by
          refine hsumℝ.congr fun ν => ?_
          simp [NNReal.coe_mul, coe_nnNorm]
        exact NNReal.summable_coe.mp hsumℝ'
      refine ⟨⟨fun _ => ρ.toNNReal, fun _ => by simp [hρpos]⟩, ?_⟩
      rw [Analytic.mem_banachSeries, Analytic.convNorm_eq_tsum_coe]
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum
    · intro hP
      rw [Analytic.mem_conv] at hP
      obtain ⟨ρ, hρ⟩ := hP
      have hsum := Analytic.summable_weighted hρ
      have hSy : P.SummableAt (fun i => ((ρ.1 i : ℝ) : ℂ)) := by
        refine hsum.congr fun ν => ?_
        rw [MvPowerSeries.term, norm_mul, MvPowerSeries.norm_evalMonomial,
          Analytic.coe_monomialEval, Finsupp.prod_fintype]
        · congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [Complex.norm_real]
        · intro i
          simp
      have hnhds : ∀ᶠ x in 𝓝 (0 : Fin m → ℂ),
          ∀ i, ‖x i‖ ≤ ‖((ρ.1 i : ℝ) : ℂ)‖ := by
        rw [Filter.eventually_all]
        intro i
        have hρi : (0 : ℝ) < ρ.1 i := by
          exact_mod_cast ρ.2 i
        have hcont : Filter.Tendsto (fun x : Fin m → ℂ => ‖x i‖) (𝓝 0) (𝓝 0) := by
          have h1 : Filter.Tendsto (fun x : Fin m → ℂ => x i) (𝓝 0) (𝓝 0) :=
            (continuous_apply i).tendsto 0
          have h2 := (continuous_norm.tendsto (0 : ℂ)).comp h1
          simpa only [Function.comp_def, norm_zero] using h2
        have hlt : ∀ᶠ x in 𝓝 (0 : Fin m → ℂ), ‖x i‖ < (ρ.1 i : ℝ) :=
          hcont.eventually (Iio_mem_nhds hρi)
        filter_upwards [hlt] with x hx
        have hnorm : ‖((ρ.1 i : ℝ) : ℂ)‖ = (ρ.1 i : ℝ) := by
          simp [abs_of_pos hρi]
        rw [hnorm]
        exact hx.le
      show ∀ᶠ x in 𝓝 (0 : Fin m → ℂ), P.SummableAt x
      filter_upwards [hnhds] with x hx using hSy.mono hx
  -- The subtype identification of the two rings of series.
  let eConv : LocalOkaRing (Fin m) ≃+* Analytic.Conv ℂ m :=
    { toFun := fun P => ⟨P.1, (hbridge P.1).mp P.2⟩
      invFun := fun P => ⟨P.1, (hbridge P.1).mpr P.2⟩
      left_inv := fun P => Subtype.ext rfl
      right_inv := fun P => Subtype.ext rfl
      map_mul' := fun P Q => Subtype.ext rfl
      map_add' := fun P Q => Subtype.ext rfl }
  have hval : ∀ P : LocalOkaRing (Fin m),
      ((eConv P : Analytic.Conv ℂ m) : MvPowerSeries (Fin m) ℂ)
        = (P : MvPowerSeries (Fin m) ℂ) := fun P => rfl
  refine ⟨(okaStalkEquiv a).trans
    ((LocalOkaRing.congrEquiv Equiv.ulift).toRingEquiv.trans eConv), ?_⟩
  intro U ha f
  have h1 : okaStalkEquiv a ((complexAffineSpace m).presheaf.germ U a ha f)
      = OkaRing.germ ha f :=
    okaStalkEquiv_germ ha f
  show ((eConv ((LocalOkaRing.congrEquiv Equiv.ulift).toRingEquiv
      (okaStalkEquiv a ((complexAffineSpace m).presheaf.germ U a ha f)))) :
      MvPowerSeries (Fin m) ℂ) = _
  rw [hval, h1]
  show ((LocalOkaRing.congrEquiv Equiv.ulift (OkaRing.germ ha f) :
      LocalOkaRing (Fin m)) : MvPowerSeries (Fin m) ℂ) = _
  rw [LocalOkaRing.congrEquiv_eq_renameEmb, LocalOkaRing.coe_renameEmb]

end HodgeAtoms
