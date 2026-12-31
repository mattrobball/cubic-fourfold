module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst.monomial_linear_expand
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator

public section

namespace HodgeAtoms

open TauCeti

/-- Coefficientwise inclusion of formal super-power series over `ℂ` into formal super-power series
over `LaurentSeries ℂ` via `HahnSeries.C`. -/
noncomputable def superMvPowerSeriesMapC {K : Type} [LinearOrder K] (p : K → ZMod 2) :
    TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ) →+*
      TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) where
  toFun f :=
    ⟨fun n => HahnSeries.C (f.coeff n), fun hn => by
      rw [f.coeff_eq_zero_of_not_oddSquarefree hn, map_zero]⟩
  map_one' := by
    refine TauCeti.SuperMvPowerSeries.ext (funext fun n => ?_)
    change HahnSeries.C ((1 : TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ)).coeff n) =
      (1 : TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff n
    rw [TauCeti.SuperMvPowerSeries.coeff_one, TauCeti.SuperMvPowerSeries.coeff_one]
    split_ifs <;> simp only [map_one, map_zero]
  map_zero' := by
    refine TauCeti.SuperMvPowerSeries.ext (funext fun n => ?_)
    change HahnSeries.C ((0 : TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ)).coeff n) =
      (0 : TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff n
    rw [TauCeti.SuperMvPowerSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero, map_zero]
  map_add' f g := by
    refine TauCeti.SuperMvPowerSeries.ext (funext fun n => ?_)
    change HahnSeries.C ((f + g).coeff n) = HahnSeries.C (f.coeff n) + HahnSeries.C (g.coeff n)
    rw [TauCeti.SuperMvPowerSeries.coeff_add, map_add]
  map_mul' f g := by
    refine TauCeti.SuperMvPowerSeries.ext_of_oddSquarefree fun n hn => ?_
    change HahnSeries.C ((f * g).coeff n) = _
    rw [superCoeff_mul f g hn, superCoeff_mul _ _ hn, map_sum]
    refine Finset.sum_congr rfl fun pq _ => ?_
    change HahnSeries.C (((-1 : ℤˣ) ^ TauCeti.koszulExponent p pq.1 pq.2) •
        (f.coeff pq.1 * g.coeff pq.2)) =
      ((-1 : ℤˣ) ^ TauCeti.koszulExponent p pq.1 pq.2) •
        (HahnSeries.C (f.coeff pq.1) * HahnSeries.C (g.coeff pq.2))
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ TauCeti.koszulExponent p pq.1 pq.2) with hu | hu
    · rw [hu, one_smul, one_smul, map_mul]
    · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg, map_mul]

/-- The `n`-th coefficient of `superMvPowerSeriesMapC p f` is `HahnSeries.C (f.coeff n)`. -/
theorem superMvPowerSeriesMapC_coeff {K : Type} [LinearOrder K] (p : K → ZMod 2)
    (f : TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) (n : K →₀ ℕ) :
    (superMvPowerSeriesMapC p f).coeff n = HahnSeries.C (f.coeff n) := by
  rfl

/-- Inclusion of a ring `R` at curve degree `0` into `TauCeti.NovikovSeries R D e` as a ring
homomorphism. -/
noncomputable def novikovSingleZeroHom {R D : Type} [Semiring R] [AddCommMonoid D] (e : D →+ ℝ) :
    R →+* TauCeti.NovikovSeries R D e where
  toFun := TauCeti.NovikovSeries.single (0 : D)
  map_one' := TauCeti.NovikovSeries.single_zero_one
  map_zero' := TauCeti.NovikovSeries.single_zero (0 : D)
  map_add' := TauCeti.NovikovSeries.single_add (0 : D)
  map_mul' x y := by rw [TauCeti.NovikovSeries.single_mul_single, zero_add]

/-- Applying `novikovSingleZeroHom e` sends `r` to `NovikovSeries.single 0 r`. -/
theorem novikovSingleZeroHom_apply {R D : Type} [Semiring R] [AddCommMonoid D] (e : D →+ ℝ)
    (r : R) : novikovSingleZeroHom e r = TauCeti.NovikovSeries.single (0 : D) r := by
  rfl

/-- The `(d, m, k)` coefficient of a signed Novikov power series substituted along a constant
complex linear change of coordinates `X_i ↦ ∑ j, U i j • X_j` is the finite sum over all
monomials `n` of degree `m.degree` of the corresponding formal-series expansion coefficient times
the `(d, n, k)` coefficient of the input series. -/
theorem novikovSuperSubstitution_lin_coeff
    {K D : Type} [Fintype K] [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (U : Matrix K K ℂ)
    {a b : TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D e}
    (h : NovikovSuperSubstitution p e
      (fun i => ∑ j, TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
          (HahnSeries.C (U i j))) *
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j)) a b)
    (d : D) (m : K →₀ ℕ) (k : ℤ) :
    (((b.coeff d).coeff m).coeff k) =
      ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) (Finsupp.degree m),
        ((((n.support.sort).map fun i =>
            (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m) *
          (((a.coeff d).coeff n).coeff k) := by
  classical
  have hV_eq : ∀ i,
      (∑ j, TauCeti.NovikovSeries.single (0 : D)
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
          (HahnSeries.C (U i j))) *
        TauCeti.NovikovSeries.single (0 : D)
          (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j) :
          TauCeti.NovikovSeries
            (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D e) =
      ((novikovSingleZeroHom e).comp (superMvPowerSeriesMapC p))
        (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) := by
    intro i
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RingHom.comp_apply, novikovSingleZeroHom_apply,
      TauCeti.NovikovSeries.single_mul_single, zero_add]
    congr 1
    refine TauCeti.SuperMvPowerSeries.ext (funext fun n => ?_)
    rw [superMvPowerSeriesMapC_coeff, TauCeti.SuperMvPowerSeries.coeff_C_mul,
      TauCeti.SuperMvPowerSeries.coeff_smul, smul_eq_mul,
      TauCeti.SuperMvPowerSeries.coeff_X, TauCeti.SuperMvPowerSeries.coeff_X]
    split_ifs <;> simp only [mul_one, mul_zero, map_zero]
  have hmon_eq : ∀ t : D × (K →₀ ℕ),
      (TauCeti.NovikovSeries.single t.1
          (1 : TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) *
        ((t.2.support.sort).map fun i =>
          (∑ j, TauCeti.NovikovSeries.single (0 : D)
            (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
              (HahnSeries.C (U i j))) *
            TauCeti.NovikovSeries.single (0 : D)
              (TauCeti.SuperMvPowerSeries.X p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j)) ^ t.2 i).prod :
          TauCeti.NovikovSeries
            (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D e) =
      TauCeti.NovikovSeries.single t.1
        (superMvPowerSeriesMapC p (((t.2.support.sort).map fun i =>
          (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ t.2 i).prod)) := by
    intro t
    have hprod :
        (((t.2.support.sort).map fun i =>
          (∑ j, TauCeti.NovikovSeries.single (0 : D)
            (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
              (HahnSeries.C (U i j))) *
            TauCeti.NovikovSeries.single (0 : D)
              (TauCeti.SuperMvPowerSeries.X p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j)) ^ t.2 i).prod :
          TauCeti.NovikovSeries
            (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D e) =
        ((novikovSingleZeroHom e).comp (superMvPowerSeriesMapC p))
          (((t.2.support.sort).map fun i =>
            (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ t.2 i).prod) := by
      rw [map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_apply, map_pow, hV_eq]
    rw [hprod, RingHom.comp_apply, novikovSingleZeroHom_apply,
      TauCeti.NovikovSeries.single_mul_single, add_zero, one_mul]
  let emb : (K →₀ ℕ) ↪ D × (K →₀ ℕ) := ⟨fun n => (d, n), fun _ _ h' => (Prod.mk.inj h').2⟩
  have hs : ∀ t : D × (K →₀ ℕ),
      ((TauCeti.NovikovSeries.single t.1
          (1 : TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) *
        ((t.2.support.sort).map fun i =>
          (∑ j, TauCeti.NovikovSeries.single (0 : D)
            (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
              (HahnSeries.C (U i j))) *
            TauCeti.NovikovSeries.single (0 : D)
              (TauCeti.SuperMvPowerSeries.X p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j)) ^ t.2 i).prod :
          TauCeti.NovikovSeries
            (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D e).coeff d).coeff m ≠ 0 →
        t ∈ (Finset.finsuppAntidiag (Finset.univ : Finset K) (Finsupp.degree m)).map emb := by
    intro t ht
    rw [hmon_eq t] at ht
    have hd : d = t.1 := by
      by_contra hne
      rw [TauCeti.NovikovSeries.coeff_single_of_ne hne, TauCeti.SuperMvPowerSeries.coeff_zero] at ht
      exact ht rfl
    subst hd
    rw [TauCeti.NovikovSeries.coeff_single_same, superMvPowerSeriesMapC_coeff] at ht
    have hdeg : t.2.degree = m.degree := by
      by_contra hne
      have h0 := orderedMonomial_linear_X_coeff_eq_zero_of_degree_ne p U t.2 m (Ne.symm hne)
      rw [h0, map_zero] at ht
      exact ht rfl
    refine Finset.mem_map.mpr ⟨t.2, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag']
    exact ⟨hdeg, Finset.subset_univ _⟩
  have hsum := novikovSuperSubstitution_coeff_eq_sum h d m _ hs
  have hcoeffk := congrArg (fun f : LaurentSeries ℂ => f.coeff k) hsum
  rw [HahnSeries.coeff_sum, Finset.sum_map] at hcoeffk
  rw [hcoeffk]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hemb : emb n = (d, n) := rfl
  rw [hemb, hmon_eq (d, n), TauCeti.NovikovSeries.coeff_single_same, superMvPowerSeriesMapC_coeff,
    HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, mul_comm]

end HodgeAtoms
