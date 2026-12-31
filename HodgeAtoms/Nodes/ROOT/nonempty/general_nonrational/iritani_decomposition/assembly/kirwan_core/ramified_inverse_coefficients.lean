module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.parity
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.slice_ramification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.admissible_coordinate_inverse_exists_unique
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import TauCeti.RingTheory.NovikovSeries.Functoriality
import TauCeti.RingTheory.LaurentSeries.Ramified
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The inverse of the ramified coordinates is the ramification of the inverse. -/
theorem admissibleInverse_ramify
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (stride : ℕ) (hs : 0 < stride)
    (T V Tθ Vθ : K → 𝒮(p,e,LaurentSeries ℂ))
    (h0 : ∀ i, ((T i).coeff 0).coeff 0 = 0)
    (h1 : ∀ i j, ((T i).coeff 0).coeff (Finsupp.single j 1) = if i = j then 1 else 0)
    (hpar : ∀ i d m, ((T i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i)
    (hTθ : ∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((T i).coeff d).coeff m).coeff (k / stride) else 0)
    (hV : IsAdmissibleCoordinateInverse p e T V)
    (hVθ : IsAdmissibleCoordinateInverse p e Tθ Vθ) :
    ∀ i d m k, (((Vθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((V i).coeff d).coeff m).coeff (k / stride) else 0 := by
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
          (1 : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m
        rw [SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp only [map_one, map_zero]
      map_zero' := by
        refine SuperMvPowerSeries.ext (funext fun m => ?_)
        change Φ ((0 : SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m) =
          (0 : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m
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
  let x (i : K) : 𝒮(p,e,LaurentSeries ℂ) :=
    NovikovSeries.single 0
      (SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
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
  have hΞ_single_X (i : K) : Ξ (x i) = x i := by
    have hΨX : Ψ (SuperMvPowerSeries.X p
        (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i) =
        SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i := by
      apply SuperMvPowerSeries.ext
      funext m
      change Φ ((SuperMvPowerSeries.X p
        (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i).coeff m) =
        (SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i).coeff m
      rw [SuperMvPowerSeries.coeff_X]
      split_ifs <;> simp only [map_one, map_zero]
    simp only [x, Ξ, NovikovSeries.mapRingHom_apply, NovikovSeries.map_single,
      AddMonoidHom.id_apply]
    change NovikovSeries.single (0 : D) (Ψ (SuperMvPowerSeries.X p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)) =
      NovikovSeries.single (0 : D) (SuperMvPowerSeries.X p
        (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    rw [hΨX]
  have htransport (V' : K → 𝒮(p,e,LaurentSeries ℂ)) (f out : 𝒮(p,e,LaurentSeries ℂ))
      (h : NovikovSuperSubstitution p e V' f out) :
      NovikovSuperSubstitution p e (fun i => Ξ (V' i)) (Ξ f) (Ξ out) := by
    rw [NovikovSuperSubstitution_def] at h ⊢
    intro d n
    let term (t : D × (K →₀ ℕ)) : LaurentSeries ℂ :=
      (f.coeff t.1).coeff t.2 *
        (((NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => V' i ^ t.2 i).prod)).coeff d).coeff n
    let termΞ (t : D × (K →₀ ℕ)) : LaurentSeries ℂ :=
      ((Ξ f).coeff t.1).coeff t.2 *
        (((NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => Ξ (V' i) ^ t.2 i).prod)).coeff d).coeff n
    have hfactor (t : D × (K →₀ ℕ)) :
        Ξ ((NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => V' i ^ t.2 i).prod)) =
        (NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => Ξ (V' i) ^ t.2 i).prod) := by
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
  choose W hW using fun i => novikovSuper_ramify_curve p e e hfin id stride hs (V i)
  simp only [id_eq] at hW
  have hΞV : ∀ i, Ξ (V i) = W i := by
    intro i
    exact hΞ_ext (hW i)
  have hΞT : ∀ i, Ξ (T i) = Tθ i := by
    intro i
    exact hΞ_ext (hTθ i)
  have hTθ0 : ∀ i, ((Tθ i).coeff 0).coeff 0 = 0 := by
    intro i
    rw [← hΞT i, hΞ_coeff, h0, map_zero]
  have hTθ1 : ∀ i j, ((Tθ i).coeff 0).coeff (Finsupp.single j 1) = if i = j then 1 else 0 := by
    intro i j
    rw [← hΞT i, hΞ_coeff, h1]
    split_ifs <;> simp only [map_one, map_zero]
  have hTθpar : ∀ i d m, ((Tθ i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i := by
    intro i d m hne
    apply hpar i d m
    intro hz
    apply hne
    rw [← hΞT i, hΞ_coeff, hz, map_zero]
  rw [isAdmissibleCoordinateInverse_iff] at hV
  have hW0 : ∀ i, ((W i).coeff 0).coeff 0 = 0 := by
    intro i
    rw [← hΞV i, hΞ_coeff, (hV i).1, map_zero]
  have hW_ad : IsAdmissibleCoordinateInverse p e Tθ W := by
    rw [isAdmissibleCoordinateInverse_iff]
    intro i
    refine ⟨hW0 i, ?_, ?_⟩
    · change NovikovSuperSubstitution p e W (Tθ i) (x i)
      have h := htransport V (T i) (x i) (hV i).2.1
      simpa only [hΞV, hΞT, hΞ_single_X] using h
    · change NovikovSuperSubstitution p e Tθ (W i) (x i)
      have h := htransport T (V i) (x i) (hV i).2.2
      simpa only [hΞV, hΞT, hΞ_single_X] using h
  obtain ⟨F, -, hunique⟩ :=
    isAdmissibleCoordinateInverse_existsUnique p e hp hfin Tθ hTθ0 hTθ1 hTθpar
  have hVθW : Vθ = W := (hunique Vθ hVθ).trans (hunique W hW_ad).symm
  intro i d m k
  rw [congrFun hVθW i]
  exact hW i d m k

end HodgeAtoms
