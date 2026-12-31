module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.substitution_weight_change

public noncomputable section

open TauCeti
namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) _ e

/-- Injective substitution by a homogeneous family reflects homogeneity, allowing
different weights on the variables before and after the change. -/
theorem novikovSuperSubstitution_reflect_weight
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (du : ℤ) (src tgt : D × (K →₀ ℕ) →+ ℤ)
    (hq : ∀ d, src (d,0) = tgt (d,0))
    (V : K → 𝒮(p,e)) (hV : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (hv : ∀ i d m k, (((V i).coeff d).coeff m).coeff k ≠ 0 →
      tgt (d,m) + du * k = src (0,Finsupp.single i 1))
    (hinj : ∀ x y out, NovikovSuperSubstitution p e V x out →
      NovikovSuperSubstitution p e V y out → x = y)
    (x y : 𝒮(p,e)) (hs : NovikovSuperSubstitution p e V x y) (δ : ℤ)
    (hy : ∀ d m k, ((y.coeff d).coeff m).coeff k ≠ 0 → tgt (d,m) + du * k = δ) :
    ∀ d m k, ((x.coeff d).coeff m).coeff k ≠ 0 → src (d,m) + du * k = δ := by
  classical
  let cut (t : D × (K →₀ ℕ)) : LaurentSeries ℂ :=
    { coeff := fun k => if src t + du * k = δ then ((x.coeff t.1).coeff t.2).coeff k else 0
      isPWO_support' := ((x.coeff t.1).coeff t.2).isPWO_support'.mono fun k hk h0 =>
        hk (by simp [h0]) }
  have hcut (t : D × (K →₀ ℕ)) : (cut t).support ⊆ ((x.coeff t.1).coeff t.2).support :=
    fun k hk h0 => hk (by simp [cut, h0])
  let X : 𝒮(p,e) :=
    { coeff := fun d =>
        { coeff := fun m => cut (d,m)
          coeff_eq_zero_of_not_oddSquarefree := fun hm => by
            apply HahnSeries.ext
            funext k
            simp [cut, SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm] }
      finite_lt := fun c => (hfin c).subset fun _ h => h.2 }
  obtain ⟨Y, hY⟩ := novikovSuperSubstitution_exists hp hfin V hV X
  have he : Y = y := by
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
      HahnSeries.ext (funext fun k => ?_))
    let N := (novikovSuper_monomials_finite hp hfin V hV d m).toFinset
    let w (t : D × (K →₀ ℕ)) := ((NovikovSeries.single t.1 1 *
        (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m
    have hN : ∀ t, w t ≠ 0 → t ∈ N := fun _ ht => (Set.Finite.mem_toFinset _).mpr ht
    have hproj : ((Y.coeff d).coeff m).coeff k =
        if tgt (d,m) + du * k = δ then ((y.coeff d).coeff m).coeff k else 0 := by
      rw [novikovSuperSubstitution_coeff_eq_sum hY d m N hN,
        novikovSuperSubstitution_coeff_eq_sum hs d m N hN, HahnSeries.coeff_sum,
        HahnSeries.coeff_sum]
      have hterm (t : D × (K →₀ ℕ)) : (cut t * w t).coeff k =
          if tgt (d,m) + du * k = δ then (((x.coeff t.1).coeff t.2) * w t).coeff k else 0 := by
        rw [HahnSeries.coeff_mul_left' ((x.coeff t.1).coeff t.2).isPWO_support (hcut t),
          HahnSeries.coeff_mul]
        split_ifs with hw
        · refine Finset.sum_congr rfl fun a ha => ?_
          have hw' : (w t).coeff a.2 ≠ 0 := (Finset.mem_antidiagonal.mp ha).2.1
          have h := novikovSuper_monomial_weight_change p e du src tgt hq V hv t d m a.2 hw'
          have ha' := (Finset.mem_antidiagonal.mp ha).2.2
          rw [← ha', mul_add] at hw
          change (if src t + du * a.1 = δ then _ else (0 : ℂ)) * _ = _
          rw [ite_eq_left (by omega)]
        · refine Finset.sum_eq_zero fun a ha => ?_
          have hw' : (w t).coeff a.2 ≠ 0 := (Finset.mem_antidiagonal.mp ha).2.1
          have h := novikovSuper_monomial_weight_change p e du src tgt hq V hv t d m a.2 hw'
          have ha' := (Finset.mem_antidiagonal.mp ha).2.2
          rw [← ha', mul_add] at hw
          change (if src t + du * a.1 = δ then _ else (0 : ℂ)) * _ = _
          rw [ite_eq_right (by omega), zero_mul]
      split_ifs with h
      · exact Finset.sum_congr rfl fun t _ => (hterm t).trans (ite_eq_left h)
      · exact Finset.sum_eq_zero fun t _ => (hterm t).trans (ite_eq_right h)
    rw [hproj]
    split_ifs with h
    · rfl
    · exact (not_ne_iff.mp fun hn => h (hy d m k hn)).symm
  have hx := hinj x X y hs (he ▸ hY)
  intro d m k hn
  by_contra h
  apply hn
  rw [hx]
  exact ite_eq_right h

end HodgeAtoms
