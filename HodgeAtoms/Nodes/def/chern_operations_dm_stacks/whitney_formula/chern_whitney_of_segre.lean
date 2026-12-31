module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.segre_operation_total
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import Mathlib.RingTheory.PowerSeries.Basic
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.segre_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.change.direct_sum_series_is_unit
import HodgeAtoms.Nodes.change.direct_sum_component_total_shift
import Mathlib.RingTheory.PowerSeries.Inverse

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Whitney formula for the total Chern operations, deduced from multiplicativity of the
total Segre series. The total Chern series of a finite locally free module is the inverse of its
total Segre series, and the coefficients from different modules commute
(`chernOperationTotal_commute`), so inverting the product
`s_t(E) = s_t(E') * s_t(E'')` gives `c_t(E) = c_t(E') * c_t(E'')`; the coefficient of `t^k`
is the Whitney convolution. -/
@[blueprint "chern_whitney_of_segre_dm_stacks"]
theorem chernWhitney_of_segre_dm_stacks
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E' E E'' : StackFiniteLocallyFreeModule Y.X) (r' r r'' : ℕ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = r')
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (hE'' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E''.pullback x).rank t = r'')
    (_ : PowerSeries.mk (segreOperationTotal Y hY E r hE) =
      PowerSeries.mk (segreOperationTotal Y hY E' r' hE') *
        PowerSeries.mk (segreOperationTotal Y hY E'' r'' hE'')) :
    ∀ k : ℕ, chernOperationTotal Y hY E r hE k =
      ∑ p ∈ Finset.antidiagonal k,
        chernOperationTotal Y hY E' r' hE' p.1 * chernOperationTotal Y hY E'' r'' hE'' p.2 := by
  have hprod : PowerSeries.mk (segreOperationTotal Y hY E r hE) =
      PowerSeries.mk (segreOperationTotal Y hY E' r' hE') *
        PowerSeries.mk (segreOperationTotal Y hY E'' r'' hE'') := by assumption
  -- For every module `F`, some unit has underlying series the total Segre series of `F`, and the
  -- total Chern operations of `F` are the coefficients of the inverse unit.
  have key : ∀ (F : StackFiniteLocallyFreeModule Y.X) (rF : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = rF),
      ∃ u : (PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))ˣ,
        (u : PowerSeries (Module.End ℚ
            (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) =
          PowerSeries.mk (segreOperationTotal Y hY F rF hF) ∧
        ∀ j : ℕ, chernOperationTotal Y hY F rF hF j =
          PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End ℚ
            (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) := by
    intro F rF hF
    obtain ⟨u, hu⟩ := directSum_series_isUnit_of_zero_eq_id
      (fun d => rationalChowGroup Y.X d)
      (segreOperationsDMStacks Y hY F rF hF).2
      (segreOperationsDMStacks_zero_eq_id Y hY F rF hF)
    have hsegfun : segreOperationTotal Y hY F rF hF =
        fun i : ℕ => DirectSum.toModule ℚ ℤ _ (fun m =>
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (i : ℤ))).comp
            ((segreOperationsDMStacks Y hY F rF hF).2 i m)) := by
      funext i
      apply DirectSum.linearMap_ext
      intro m
      apply LinearMap.ext
      intro γ
      simp only [LinearMap.comp_apply, segreOperationTotal_lof, DirectSum.toModule_lof]
    have hseg : (u : PowerSeries (Module.End ℚ
        (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) =
        PowerSeries.mk (segreOperationTotal Y hY F rF hF) := by
      rw [hu, hsegfun]
    have hseg0 : segreOperationTotal Y hY F rF hF 0 = 1 := by
      have hcast {a b : ℤ} (h : a = b) (z : rationalChowGroup Y.X a) :
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) b
            ((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ]
                rationalChowGroup Y.X a) :
              rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b) z) =
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) a z := by
        cases h
        rfl
      apply DirectSum.linearMap_ext
      intro m
      apply LinearMap.ext
      intro γ
      simp only [LinearMap.comp_apply]
      rw [segreOperationTotal_lof,
        segreOperationsDMStacks_zero_eq_id Y hY F rF hF m]
      exact hcast (by simp : m = m - ((0 : ℕ) : ℤ)) γ
    have hmul : (u : PowerSeries (Module.End ℚ
        (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) *
        (↑u⁻¹ : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) = 1 :=
      Units.mul_inv u
    have hcu : ∀ i : ℕ, PowerSeries.coeff i
        (u : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) =
        segreOperationTotal Y hY F rF hF i := by
      intro i
      rw [hseg, PowerSeries.coeff_mk]
    have hcompseg : ∀ (p : ℕ) (t : ℤ)
        (z : DirectSum ℤ (fun d => rationalChowGroup Y.X d)),
        DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) t
            (segreOperationTotal Y hY F rF hF p z) =
          cast (congrArg (rationalChowGroup Y.X) (add_sub_cancel_right t (p : ℤ)))
            ((segreOperationsDMStacks Y hY F rF hF).2 p (t + (p : ℤ))
              (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d)
                (t + (p : ℤ)) z)) := by
      intro p t z
      have h := directSum_component_totalShift (fun d => rationalChowGroup Y.X d) (p : ℤ)
        (t + (p : ℤ)) (fun i => (segreOperationsDMStacks Y hY F rF hF).2 p i)
      have hz := LinearMap.congr_fun h z
      simp only [LinearMap.comp_apply] at hz
      have hcastcomp : ∀ {a b : ℤ} (h : a = b)
          (x : DirectSum ℤ (fun d => rationalChowGroup Y.X d)),
          cast (congrArg (rationalChowGroup Y.X) h)
              (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) a x) =
            DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) b x := by
        intro a b h x
        cases h
        rfl
      rw [congrFun hsegfun p, ← hcastcomp (add_sub_cancel_right t (p : ℤ))
        (DirectSum.toModule ℚ ℤ _ (fun m =>
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (p : ℤ))).comp
            ((segreOperationsDMStacks Y hY F rF hF).2 p m)) z), hz]
    have hcast0 : ∀ {a b : ℤ} (h : a = b),
        cast (congrArg (rationalChowGroup Y.X) h) (0 : rationalChowGroup Y.X a) =
          (0 : rationalChowGroup Y.X b) := by
      intro a b h
      cases h
      rfl
    have hcomp_ne {d e : ℤ} (h : d ≠ e) (z : rationalChowGroup Y.X e) :
        DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) e z) = 0 := by
      have hh := LinearMap.congr_fun
        (DirectSum.component_comp_lof (R := ℚ) (M := fun d => rationalChowGroup Y.X d) d e) z
      simpa only [LinearMap.comp_apply, dite_eq_right (fun he : e = d => h he.symm),
        LinearMap.zero_apply] using hh
    -- The coefficients of `↑u⁻¹` are homogeneous of degree `-j`.
    have hvanish : ∀ (j : ℕ) (m d : ℤ) (γ : rationalChowGroup Y.X m),
        d ≠ m - (j : ℤ) →
        DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
            (PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End ℚ
                (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro m d γ hd
        by_cases hj : j = 0
        · subst hj
          have hcoeff0 : PowerSeries.coeff 0 (↑u⁻¹ : PowerSeries (Module.End ℚ
              (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) = 1 := by
            have hmul0 : PowerSeries.coeff 0 (u : PowerSeries (Module.End ℚ
                  (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) *
                PowerSeries.coeff 0 (↑u⁻¹ : PowerSeries (Module.End ℚ
                  (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) = 1 := by
              simpa only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
                Finset.sum_singleton, PowerSeries.coeff_one, ↓reduceIte] using
                congrArg (PowerSeries.coeff 0) hmul
            rwa [hcu 0, hseg0, one_mul] at hmul0
          rw [hcoeff0]
          have hd' : d ≠ m := by simpa using hd
          exact hcomp_ne hd' γ
        · have hcoeffj := congrArg (PowerSeries.coeff j) hmul
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right hj] at hcoeffj
          simp only [hcu] at hcoeffj
          have happ := LinearMap.congr_fun hcoeffj
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)
          simp only [LinearMap.sum_apply, mul_apply_eq_comp,
            LinearMap.zero_apply] at happ
          have hcomp := congrArg
            (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d) happ
          simp only [map_sum] at hcomp
          have hrw1 : (∑ p ∈ Finset.antidiagonal j,
              DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
                (segreOperationTotal Y hY F rF hF p.1
                  (PowerSeries.coeff p.2 (↑u⁻¹ : PowerSeries (Module.End ℚ
                      (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
                    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)))) =
              ∑ i ∈ Finset.range (j + 1),
                DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
                  (segreOperationTotal Y hY F rF hF i
                    (PowerSeries.coeff (j - i) (↑u⁻¹ : PowerSeries (Module.End ℚ
                        (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
                      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) :=
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
                (segreOperationTotal Y hY F rF hF a
                  (PowerSeries.coeff b (↑u⁻¹ : PowerSeries (Module.End ℚ
                      (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
                    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)))) j
          have hrw2 : (∑ i ∈ Finset.range (j + 1),
                DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
                  (segreOperationTotal Y hY F rF hF i
                    (PowerSeries.coeff (j - i) (↑u⁻¹ : PowerSeries (Module.End ℚ
                        (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
                      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)))) =
              (∑ i ∈ Finset.range j,
                DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
                  (segreOperationTotal Y hY F rF hF (i + 1)
                    (PowerSeries.coeff (j - (i + 1)) (↑u⁻¹ : PowerSeries (Module.End ℚ
                        (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
                      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)))) +
              DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
                (segreOperationTotal Y hY F rF hF 0
                  (PowerSeries.coeff (j - 0) (↑u⁻¹ : PowerSeries (Module.End ℚ
                      (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
                    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) :=
            Finset.sum_range_succ' _ _
          rw [hrw1, hrw2] at hcomp
          have hrest : ∑ i ∈ Finset.range j,
              DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
                (segreOperationTotal Y hY F rF hF (i + 1)
                  (PowerSeries.coeff (j - (i + 1)) (↑u⁻¹ : PowerSeries (Module.End ℚ
                      (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
                    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [Finset.mem_range] at hi
            have hle : i + 1 ≤ j := hi
            have hlt : j - (i + 1) < j := by omega
            have hne : d + ((i + 1 : ℕ) : ℤ) ≠ m - ((j - (i + 1) : ℕ) : ℤ) := by
              intro he
              apply hd
              omega
            rw [hcompseg (i + 1) d _, ih (j - (i + 1)) hlt m (d + ((i + 1 : ℕ) : ℤ)) γ hne,
              map_zero, hcast0 (add_sub_cancel_right d ((i + 1 : ℕ) : ℤ))]
          rw [hrest, zero_add] at hcomp
          simpa only [Nat.sub_zero, hseg0, map_zero, Module.End.one_apply] using hcomp
    refine ⟨u, hseg, fun j => ?_⟩
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    apply DirectSum.ext_iff.mpr
    intro d
    change DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
        (chernOperationTotal Y hY F rF hF j
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) =
      DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) d
        (PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End ℚ
            (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ))
    by_cases hd : d = m - (j : ℤ)
    · subst hd
      rw [chernOperationTotal_lof, DirectSum.component.lof_self]
      have hc := LinearMap.congr_fun
        (chernOperationsDMStacks_coeff_of_unit Y hY F rF hF u hu j m) γ
      simpa only [LinearMap.comp_apply] using hc
    · rw [chernOperationTotal_lof, hcomp_ne hd, hvanish j m d γ hd]
  obtain ⟨uE, huEseg, huE⟩ := key E r hE
  obtain ⟨uE', huE'seg, huE'⟩ := key E' r' hE'
  obtain ⟨uE'', huE''seg, huE''⟩ := key E'' r'' hE''
  have hu_eq : uE' * uE'' = uE := by
    apply Units.ext
    rw [Units.val_mul, huE'seg, huE''seg, huEseg]
    exact hprod.symm
  have hmk : ∀ (F : StackFiniteLocallyFreeModule Y.X) (rF : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = rF)
      (v : (PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))ˣ)
      (hv : ∀ j : ℕ, chernOperationTotal Y hY F rF hF j =
        PowerSeries.coeff j (↑v⁻¹ : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))),
      PowerSeries.mk (chernOperationTotal Y hY F rF hF) =
        (↑v⁻¹ : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) := by
    intro F rF hF v hv
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_mk, hv j]
  have hcomm_series : Commute
      (↑uE'⁻¹ : PowerSeries (Module.End ℚ
        (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
      (↑uE''⁻¹ : PowerSeries (Module.End ℚ
        (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) := by
    show (↑uE'⁻¹ : PowerSeries (Module.End ℚ
        (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) *
        (↑uE''⁻¹ : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) =
      (↑uE''⁻¹ : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) *
        (↑uE'⁻¹ : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp only [← huE', ← huE'']
    trans ∑ p ∈ Finset.antidiagonal k,
      chernOperationTotal Y hY E'' r'' hE'' p.2 * chernOperationTotal Y hY E' r' hE' p.1
    · apply Finset.sum_congr rfl
      intro p _
      exact (chernOperationTotal_commute Y hY E' E'' r' r'' hE' hE'' p.1 p.2).eq
    · exact Finset.Nat.sum_antidiagonal_swap.symm
  have hser : PowerSeries.mk (chernOperationTotal Y hY E r hE) =
      PowerSeries.mk (chernOperationTotal Y hY E' r' hE') *
        PowerSeries.mk (chernOperationTotal Y hY E'' r'' hE'') := by
    rw [hmk E r hE uE huE, hmk E' r' hE' uE' huE', hmk E'' r'' hE'' uE'' huE'']
    have hinv : uE⁻¹ = uE''⁻¹ * uE'⁻¹ := by
      rw [← hu_eq, mul_inv_rev]
    calc (↑uE⁻¹ : PowerSeries (Module.End ℚ
            (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))
        = (↑(uE''⁻¹ * uE'⁻¹) : PowerSeries (Module.End ℚ
            (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) :=
          congrArg Units.val hinv
      _ = (↑uE''⁻¹ : PowerSeries (Module.End ℚ
              (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) *
            (↑uE'⁻¹ : PowerSeries (Module.End ℚ
              (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) :=
          Units.val_mul _ _
      _ = (↑uE'⁻¹ : PowerSeries (Module.End ℚ
              (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) *
            (↑uE''⁻¹ : PowerSeries (Module.End ℚ
              (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) :=
          hcomm_series.eq.symm
  intro k
  have hk := congrArg (PowerSeries.coeff k) hser
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_mul] using hk

end HodgeAtoms.Stack
