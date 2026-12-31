module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import TauCeti.RingTheory.NovikovSeries.Functoriality
import TauCeti.RingTheory.LaurentSeries.Ramified

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Stretching the Laurent variable (the coefficient at the multiple of the stride is the
original coefficient at the quotient exponent, and the other coefficients are zero) preserves
admissible substitution. -/
@[blueprint "novikov_super_stretch_substitution"]
theorem novikovSuper_stretch_substitution
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (stride : ℕ) (hs : 0 < stride)
    (V : K → 𝒮(p,e,LaurentSeries ℂ)) (f out : 𝒮(p,e,LaurentSeries ℂ))
    (V' : K → 𝒮(p,e,LaurentSeries ℂ)) (f' out' : 𝒮(p,e,LaurentSeries ℂ))
    (hV' : ∀ i d m k, (((V' i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((V i).coeff d).coeff m).coeff (k / stride) else 0)
    (hf' : ∀ d m k, ((f'.coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then ((f.coeff d).coeff m).coeff (k / stride) else 0)
    (hout' : ∀ d m k, ((out'.coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then ((out.coeff d).coeff m).coeff (k / stride) else 0)
    (h : NovikovSuperSubstitution p e V f out) :
    NovikovSuperSubstitution p e V' f' out' := by
  classical
  let s : ℕ+ := ⟨stride, hs⟩
  let Φ : LaurentSeries ℂ →+* LaurentSeries ℂ := LaurentSeries.expand ℂ s
  let Ψ : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) →+*
      SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) :=
    { toFun := fun f =>
        ⟨fun m => Φ (f.coeff m), fun hn => by
          rw [f.coeff_eq_zero_of_not_oddSquarefree hn, map_zero]⟩
      map_one' := by
        refine SuperMvPowerSeries.ext (funext fun m => ?_)
        change Φ ((1 : SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m) =
          (1 : SuperMvPowerSeries p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m
        rw [SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp only [map_one, map_zero]
      map_zero' := by
        refine SuperMvPowerSeries.ext (funext fun m => ?_)
        change Φ ((0 : SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m) =
          (0 : SuperMvPowerSeries p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m
        rw [SuperMvPowerSeries.coeff_zero, map_zero]
      map_add' := fun f g => by
        refine SuperMvPowerSeries.ext (funext fun m => ?_)
        change Φ ((f + g).coeff m) = Φ (f.coeff m) + Φ (g.coeff m)
        rw [SuperMvPowerSeries.coeff_add, map_add]
      map_mul' := fun f g => by
        refine SuperMvPowerSeries.ext_of_oddSquarefree fun m hm => ?_
        change Φ ((f * g).coeff m) = _
        rw [superCoeff_mul f g hm, superCoeff_mul _ _ hm, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        change Φ (((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) •
          (f.coeff q.1 * g.coeff q.2)) =
          ((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) • (Φ (f.coeff q.1) * Φ (g.coeff q.2))
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) with hu | hu
        · rw [hu, one_smul, one_smul, map_mul]
        · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg, map_mul] }
  let Ξ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ) :=
    NovikovSeries.mapRingHom Ψ (AddMonoidHom.id D) NovikovSeries.exists_period_rescale_id
  have hΞ_coeff (a : 𝒮(p,e,LaurentSeries ℂ)) (d : D) (m : K →₀ ℕ) :
      ((Ξ a).coeff d).coeff m = Φ ((a.coeff d).coeff m) := by
    simp only [Ξ, NovikovSeries.mapRingHom_apply, NovikovSeries.coeff_map_id_right]
    rfl
  have hΞ_coeff_k (a : 𝒮(p,e,LaurentSeries ℂ)) (d : D) (m : K →₀ ℕ) (k : ℤ) :
      (((Ξ a).coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then (((a.coeff d).coeff m).coeff (k / stride)) else 0 := by
    rw [hΞ_coeff]
    change (LaurentSeries.expand ℂ s ((a.coeff d).coeff m)).coeff k =
      if (s : ℤ) ∣ k then (((a.coeff d).coeff m).coeff (k / (s : ℤ))) else 0
    by_cases hk : (s : ℤ) ∣ k
    · obtain ⟨j, rfl⟩ := hk
      rw [ite_eq_left ⟨j, rfl⟩, LaurentSeries.coeff_expand_mul,
        Int.mul_ediv_cancel_left j (by exact_mod_cast hs.ne')]
    · rw [ite_eq_right hk, LaurentSeries.coeff_expand_of_not_dvd s _ hk]
  have hΞ_ext {a b : 𝒮(p,e,LaurentSeries ℂ)}
      (hab : ∀ d m k, (((b.coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then (((a.coeff d).coeff m).coeff (k / stride)) else 0)) :
      Ξ a = b := by
    apply NovikovSeries.ext
    intro d
    apply SuperMvPowerSeries.ext
    funext m
    apply HahnSeries.ext
    funext k
    exact (hΞ_coeff_k a d m k).trans (hab d m k).symm
  have hΞ_single_one (d' : D) :
      Ξ (NovikovSeries.single d' 1) = NovikovSeries.single d' 1 := by
    simp only [Ξ, NovikovSeries.mapRingHom_apply, NovikovSeries.map_single,
      AddMonoidHom.id_apply]
    change NovikovSeries.single d' (Ψ 1) = NovikovSeries.single d' 1
    rw [map_one]
  have htransport : NovikovSuperSubstitution p e (fun i => Ξ (V i)) (Ξ f) (Ξ out) := by
    rw [NovikovSuperSubstitution_def] at h ⊢
    intro d n
    let term (t : D × (K →₀ ℕ)) : LaurentSeries ℂ :=
      (f.coeff t.1).coeff t.2 *
        (((NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => V i ^ t.2 i).prod)).coeff d).coeff n
    let termΞ (t : D × (K →₀ ℕ)) : LaurentSeries ℂ :=
      ((Ξ f).coeff t.1).coeff t.2 *
        (((NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => Ξ (V i) ^ t.2 i).prod)).coeff d).coeff n
    have hfactor (t : D × (K →₀ ℕ)) :
        Ξ ((NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => V i ^ t.2 i).prod)) =
        (NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => Ξ (V i) ^ t.2 i).prod) := by
      rw [map_mul, map_list_prod, hΞ_single_one]
      simp only [List.map_map, Function.comp_def, map_pow]
    have hterm (t : D × (K →₀ ℕ)) : termΞ t = Φ (term t) := by
      dsimp only [term, termΞ]
      rw [← hfactor t, hΞ_coeff, hΞ_coeff, map_mul]
    have hd := h d n
    change (Function.support term).Finite ∧
      (out.coeff d).coeff n = ∑ᶠ t, term t at hd
    change (Function.support termΞ).Finite ∧
      ((Ξ out).coeff d).coeff n = ∑ᶠ t, termΞ t
    obtain ⟨hfinite, hout⟩ := hd
    constructor
    · refine Set.Finite.subset hfinite ?_
      intro t ht
      change termΞ t ≠ 0 at ht
      change term t ≠ 0
      intro hzero
      apply ht
      rw [hterm t, hzero, map_zero]
    · calc
        ((Ξ out).coeff d).coeff n = Φ ((out.coeff d).coeff n) := hΞ_coeff out d n
        _ = Φ (∑ᶠ t, term t) := congrArg Φ hout
        _ = ∑ᶠ t, Φ (term t) := map_finsum Φ hfinite
        _ = ∑ᶠ t, termΞ t := finsum_congr fun t => (hterm t).symm
  have hΞV : ∀ i, Ξ (V i) = V' i := fun i => hΞ_ext (hV' i)
  have hΞf : Ξ f = f' := hΞ_ext hf'
  have hΞout : Ξ out = out' := hΞ_ext hout'
  have h := htransport
  rw [hΞf, hΞout, show (fun i => Ξ (V i)) = V' from funext hΞV] at h
  exact h

/-- The stretched series exist, with the fibre coefficient formula, and admissible
substitution is preserved by stretching. -/
@[blueprint "exists_novikovSuperSubstitution_stretch"]
theorem exists_novikovSuperSubstitution_stretch
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (stride : ℕ) (hs : 0 < stride)
    (V : K → 𝒮(p,e,LaurentSeries ℂ)) (f out : 𝒮(p,e,LaurentSeries ℂ))
    (h : NovikovSuperSubstitution p e V f out) :
    ∃ V' : K → 𝒮(p,e,LaurentSeries ℂ), ∃ f' : 𝒮(p,e,LaurentSeries ℂ),
      ∃ out' : 𝒮(p,e,LaurentSeries ℂ),
      (∀ i d m k, (((V' i).coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then (((V i).coeff d).coeff m).coeff (k / stride) else 0) ∧
      (∀ d m k, ((f'.coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then ((f.coeff d).coeff m).coeff (k / stride) else 0) ∧
      (∀ d m k, ((out'.coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then ((out.coeff d).coeff m).coeff (k / stride) else 0) ∧
      NovikovSuperSubstitution p e V' f' out' := by
  classical
  let s : ℕ+ := ⟨stride, hs⟩
  let Φ : LaurentSeries ℂ →+* LaurentSeries ℂ := LaurentSeries.expand ℂ s
  let Ψ : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) →+*
      SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) :=
    { toFun := fun f =>
        ⟨fun m => Φ (f.coeff m), fun hn => by
          rw [f.coeff_eq_zero_of_not_oddSquarefree hn, map_zero]⟩
      map_one' := by
        refine SuperMvPowerSeries.ext (funext fun m => ?_)
        change Φ ((1 : SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m) =
          (1 : SuperMvPowerSeries p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m
        rw [SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp only [map_one, map_zero]
      map_zero' := by
        refine SuperMvPowerSeries.ext (funext fun m => ?_)
        change Φ ((0 : SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m) =
          (0 : SuperMvPowerSeries p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m
        rw [SuperMvPowerSeries.coeff_zero, map_zero]
      map_add' := fun f g => by
        refine SuperMvPowerSeries.ext (funext fun m => ?_)
        change Φ ((f + g).coeff m) = Φ (f.coeff m) + Φ (g.coeff m)
        rw [SuperMvPowerSeries.coeff_add, map_add]
      map_mul' := fun f g => by
        refine SuperMvPowerSeries.ext_of_oddSquarefree fun m hm => ?_
        change Φ ((f * g).coeff m) = _
        rw [superCoeff_mul f g hm, superCoeff_mul _ _ hm, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        change Φ (((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) •
          (f.coeff q.1 * g.coeff q.2)) =
          ((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) • (Φ (f.coeff q.1) * Φ (g.coeff q.2))
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) with hu | hu
        · rw [hu, one_smul, one_smul, map_mul]
        · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg, map_mul] }
  let Ξ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ) :=
    NovikovSeries.mapRingHom Ψ (AddMonoidHom.id D) NovikovSeries.exists_period_rescale_id
  have hΞ_coeff (a : 𝒮(p,e,LaurentSeries ℂ)) (d : D) (m : K →₀ ℕ) :
      ((Ξ a).coeff d).coeff m = Φ ((a.coeff d).coeff m) := by
    simp only [Ξ, NovikovSeries.mapRingHom_apply, NovikovSeries.coeff_map_id_right]
    rfl
  have hΞ_coeff_k (a : 𝒮(p,e,LaurentSeries ℂ)) (d : D) (m : K →₀ ℕ) (k : ℤ) :
      (((Ξ a).coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then (((a.coeff d).coeff m).coeff (k / stride)) else 0 := by
    rw [hΞ_coeff]
    change (LaurentSeries.expand ℂ s ((a.coeff d).coeff m)).coeff k =
      if (s : ℤ) ∣ k then (((a.coeff d).coeff m).coeff (k / (s : ℤ))) else 0
    by_cases hk : (s : ℤ) ∣ k
    · obtain ⟨j, rfl⟩ := hk
      rw [ite_eq_left ⟨j, rfl⟩, LaurentSeries.coeff_expand_mul,
        Int.mul_ediv_cancel_left j (by exact_mod_cast hs.ne')]
    · rw [ite_eq_right hk, LaurentSeries.coeff_expand_of_not_dvd s _ hk]
  refine ⟨fun i => Ξ (V i), Ξ f, Ξ out, ?_, ?_, ?_, ?_⟩
  · intro i d m k
    exact hΞ_coeff_k (V i) d m k
  · intro d m k
    exact hΞ_coeff_k f d m k
  · intro d m k
    exact hΞ_coeff_k out d m k
  · exact novikovSuper_stretch_substitution p e stride hs V f out
      (fun i => Ξ (V i)) (Ξ f) (Ξ out)
      (fun i d m k => hΞ_coeff_k (V i) d m k)
      (fun d m k => hΞ_coeff_k f d m k)
      (fun d m k => hΞ_coeff_k out d m k) h

/-- Put a loop variable `z` into the coefficients of a series: the coefficient at `z^0` is the
original series, the other powers of `z` are zero, read coefficientwise along a coefficientwise
`LaurentPolynomial.C`. Then substitution into the loop coefficients is the loop bulk
substitution of the admissible substitution. -/
@[blueprint "exists_isLoopBulkSubstitution_of_novikovSuperSubstitution"]
theorem exists_isLoopBulkSubstitution_of_novikovSuperSubstitution
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (u : K → 𝒮(p,e,LaurentSeries ℂ)) (f out : 𝒮(p,e,LaurentSeries ℂ))
    (h : NovikovSuperSubstitution p e u f out) :
    ∃ F G : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)),
      (∀ d m k z, (((F.coeff d).coeff m).coeff k).coeff z =
        if z = 0 then ((f.coeff d).coeff m).coeff k else 0) ∧
      (∀ d m k z, (((G.coeff d).coeff m).coeff k).coeff z =
        if z = 0 then ((out.coeff d).coeff m).coeff k else 0) ∧
      IsLoopBulkSubstitution p e u F G := by
  classical
  let Φ : LaurentSeries ℂ →+* LaurentSeries (LaurentPolynomial ℂ) :=
    HahnSeries.mapRingHom LaurentPolynomial.C
  let Ψ : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) →+*
      SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
        (LaurentSeries (LaurentPolynomial ℂ))) :=
    { toFun := fun f =>
        ⟨fun m => Φ (f.coeff m), fun hn => by
          rw [f.coeff_eq_zero_of_not_oddSquarefree hn, map_zero]⟩
      map_one' := by
        refine SuperMvPowerSeries.ext (funext fun m => ?_)
        change Φ ((1 : SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m) =
          (1 : SuperMvPowerSeries p
            (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
              (LaurentSeries (LaurentPolynomial ℂ)))).coeff m
        rw [SuperMvPowerSeries.coeff_one, SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp only [map_one, map_zero]
      map_zero' := by
        refine SuperMvPowerSeries.ext (funext fun m => ?_)
        change Φ ((0 : SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m) =
          (0 : SuperMvPowerSeries p
            (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
              (LaurentSeries (LaurentPolynomial ℂ)))).coeff m
        rw [SuperMvPowerSeries.coeff_zero, map_zero, SuperMvPowerSeries.coeff_zero]
      map_add' := fun f g => by
        refine SuperMvPowerSeries.ext (funext fun m => ?_)
        change Φ ((f + g).coeff m) = Φ (f.coeff m) + Φ (g.coeff m)
        rw [SuperMvPowerSeries.coeff_add, map_add]
      map_mul' := fun f g => by
        refine SuperMvPowerSeries.ext_of_oddSquarefree fun m hm => ?_
        change Φ ((f * g).coeff m) = _
        rw [superCoeff_mul f g hm, superCoeff_mul _ _ hm, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        change Φ (((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) •
          (f.coeff q.1 * g.coeff q.2)) =
          ((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) • (Φ (f.coeff q.1) * Φ (g.coeff q.2))
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) with hu | hu
        · rw [hu, one_smul, one_smul, map_mul]
        · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg, map_mul] }
  let Ξ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) :=
    NovikovSeries.mapRingHom Ψ (AddMonoidHom.id D) NovikovSeries.exists_period_rescale_id
  have hΞ (a : 𝒮(p,e,LaurentSeries ℂ)) (d : D) (m : K →₀ ℕ) :
      ((Ξ a).coeff d).coeff m = Φ ((a.coeff d).coeff m) := by
    simp only [Ξ, NovikovSeries.mapRingHom_apply, NovikovSeries.coeff_map_id_right]
    rfl
  have hΞk (a : 𝒮(p,e,LaurentSeries ℂ)) (d : D) (m : K →₀ ℕ) (k : ℤ) (z : ℤ) :
      ((((Ξ a).coeff d).coeff m).coeff k).coeff z =
        if z = 0 then ((a.coeff d).coeff m).coeff k else 0 := by
    rw [hΞ a d m, HahnSeries.coeff_mapRingHom, LaurentPolynomial.C_apply]
  refine ⟨Ξ f, Ξ out, ?_, ?_, ?_⟩
  · intro d m k z
    exact hΞk f d m k z
  · intro d m k z
    exact hΞk out d m k z
  · rw [isLoopBulkSubstitution_iff]
    intro z
    by_cases hz : z = 0
    · subst hz
      refine ⟨f, out, ?_, h⟩
      intro d m k
      constructor
      · change ((f.coeff d).coeff m).coeff k =
          ((((Ξ f).coeff d).coeff m).coeff k).coeff (0 : ℤ)
        rw [hΞk f d m k (0 : ℤ), ite_eq_left rfl]
      · change ((out.coeff d).coeff m).coeff k =
          ((((Ξ out).coeff d).coeff m).coeff k).coeff (0 : ℤ)
        rw [hΞk out d m k (0 : ℤ), ite_eq_left rfl]
    · refine ⟨0, 0, ?_, ?_⟩
      · intro d m k
        constructor
        · simp only [NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero,
            HahnSeries.coeff_zero]
          rw [hΞk f d m k z, ite_eq_right hz]
        · simp only [NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero,
            HahnSeries.coeff_zero]
          rw [hΞk out d m k z, ite_eq_right hz]
      · rw [NovikovSuperSubstitution_def]
        intro d n
        let term (t : D × (K →₀ ℕ)) : LaurentSeries ℂ :=
          ((0 : 𝒮(p,e,LaurentSeries ℂ)).coeff t.1).coeff t.2 *
            (((NovikovSeries.single t.1 1) *
              (((t.2.support.sort).map fun i => u i ^ t.2 i).prod)).coeff d).coeff n
        have hterm : ∀ t, term t = 0 := by
          intro t
          dsimp only [term]
          rw [NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero, zero_mul]
        change (Function.support term).Finite ∧
          ((0 : 𝒮(p,e,LaurentSeries ℂ)).coeff d).coeff n = ∑ᶠ t, term t
        constructor
        · refine Set.Finite.subset Set.finite_empty ?_
          intro t ht
          exact ht (hterm t)
        · rw [NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero]
          rw [finsum_congr hterm, finsum_zero]

end HodgeAtoms
