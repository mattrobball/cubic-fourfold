module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.finset
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.linear
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Fixed-divisor Fourier images are compatible with sums which are finite in every curve degree
and bulk monomial, provided every output exponent is reached from finitely many curve degrees. -/
@[blueprint "fixed_divisor_fourier_image_finsum"]
theorem fixedDivisorFourierImage_finsum (F : Type) [TopologicalSpace F]
    {D L M T : Type} [AddCommGroup L] [Nonempty T] (coord : D → L) (step : L) (base : Bool)
    (hfib : ∀ l : L, {u : D × ℤ | coord u.1 + u.2 • step = l}.Finite) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ {point : Subalgebra.center ℂ A} {normal : ℤ → B} {f : T → D → M → B}
      {out : T → L → M → ℤ → OrdinaryCohomologyRing F ℂ},
      (∀ t, FixedDivisorFourierImage F coord step base point normal (f t) (out t)) →
      (∀ d m, {t : T | f t d m ≠ 0}.Finite) →
      FixedDivisorFourierImage F coord step base point normal (fun d m => ∑ᶠ t, f t d m)
        (fun l m n => ∑ᶠ t, out t l m n) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A point normal f out himg hfin
  classical
  obtain ⟨t0⟩ : Nonempty T := inferInstance
  choose units mode hu hm ho using fun t =>
    (fixedDivisorFourierImage_def F coord step base point normal (f t) (out t)).mp (himg t)
  have hunits_eq : ∀ t, units t = units t0 := fun t =>
    funext fun c => Units.ext (Subtype.ext ((hu t c).trans (hu t0 c).symm))
  have hmode_zero : ∀ (t : T) (d : D) (m : M) (k : ℤ), f t d m = 0 → mode t d m k = 0 := by
    intro t d m k hf
    have h := hm t d m k
    rw [hunits_eq t, hf, map_zero, mul_zero] at h
    exact regularFixedDivisorKirwanValue_unique F point h
      (regularFixedDivisorKirwanValue_zero F point)
  have hmode_fin : ∀ (d : D) (m : M) (k : ℤ),
      (Function.support fun t => mode t d m k).Finite := by
    intro d m k
    refine (hfin d m).subset fun t ht => ?_
    simp only [Function.mem_support] at ht
    exact fun hf => ht (hmode_zero t d m k hf)
  have hcoeff_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → A) (n : ℤ),
      (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
    intro ι s g n
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  let modeSum : D → M → ℤ → A := fun d m k => ∑ᶠ t, mode t d m k
  have hkirwan : ∀ d m k, RegularFixedDivisorKirwanValue F point
      ((iritaniChernMultiplier (R := Subring.center B) (units t0) (if base then -k else k)).1.1 *
        localizedBorelTranslate F (fun _ _ => rfl) (-k) ((fun d m => ∑ᶠ t, f t d m) d m))
      (modeSum d m k) := by
    intro d m k
    show RegularFixedDivisorKirwanValue F point
      ((iritaniChernMultiplier (R := Subring.center B) (units t0) (if base then -k else k)).1.1 *
        localizedBorelTranslate F (fun _ _ => rfl) (-k) (∑ᶠ t, f t d m))
      (∑ᶠ t, mode t d m k)
    have hsuppf : Function.support (fun t => f t d m) ⊆ ↑(hfin d m).toFinset := by
      intro t ht
      rw [Finset.mem_coe]
      exact (Set.Finite.mem_toFinset _).mpr ht
    have hsuppmode : Function.support (fun t => mode t d m k) ⊆ ↑(hfin d m).toFinset := by
      intro t ht
      rw [Finset.mem_coe]
      refine (Set.Finite.mem_toFinset _).mpr fun hf => ht (hmode_zero t d m k hf)
    have h1 : localizedBorelTranslate F (fun _ _ => rfl) (-k) (∑ᶠ t, f t d m) =
        ∑ t ∈ (hfin d m).toFinset,
          localizedBorelTranslate F (fun _ _ => rfl) (-k) (f t d m) := by
      rw [finsum_eq_sum_of_support_subset _ hsuppf]
      exact map_sum _ _ _
    rw [h1, Finset.mul_sum, finsum_eq_sum_of_support_subset _ hsuppmode]
    exact regularFixedDivisorKirwanValue_finset_sum F point _ _ _ fun t _ => by
      have h := hm t d m k
      rwa [hunits_eq t] at h
  refine (fixedDivisorFourierImage_def F coord step base point normal _ _).mpr
    ⟨units t0, modeSum, hu t0, hkirwan, fun l m n => ?_⟩
  dsimp only
  set Sf := (hfib l).toFinset with hSfDef
  set T0 := Sf.biUnion (fun u => (hfin u.1 m).toFinset) with hT0Def
  have hSf_mem : ∀ u, u ∈ Sf ↔ coord u.1 + u.2 • step = l := by
    intro u
    rw [hSfDef]
    exact Set.Finite.mem_toFinset _
  have hT0_mem : ∀ t, t ∈ T0 ↔ ∃ u ∈ Sf, t ∈ (hfin u.1 m).toFinset := by
    intro t
    rw [hT0Def]
    exact Finset.mem_biUnion
  have hf0_of_not_mem : ∀ {t : T} {u : D × ℤ}, t ∉ (hfin u.1 m).toFinset →
      f t u.1 m = 0 := by
    intro t u ht
    by_contra hf
    exact ht ((Set.Finite.mem_toFinset _).mpr hf)
  have h1 : ∀ t, out t l m n =
      ∑ u ∈ Sf, (if coord u.1 + u.2 • step = l then (mode t u.1 m u.2).coeff n else 0) := by
    intro t
    obtain ⟨-, he⟩ := ho t l m n
    dsimp only at he
    rw [he]
    refine finsum_eq_sum_of_support_subset _ fun u hu => ?_
    rw [Finset.mem_coe, hSf_mem]
    by_cases hc : coord u.1 + u.2 • step = l
    · exact hc
    · exfalso
      simp only [Function.mem_support] at hu
      rw [ite_eq_right hc] at hu
      exact hu rfl
  have h2 : ∀ t, t ∉ T0 → out t l m n = 0 := by
    intro t ht
    rw [h1 t]
    refine Finset.sum_eq_zero fun u hu => ?_
    by_cases hc : coord u.1 + u.2 • step = l
    · have ht_u : t ∉ (hfin u.1 m).toFinset := fun hmem =>
        ht ((hT0_mem t).mpr ⟨u, hu, hmem⟩)
      rw [ite_eq_left hc, hmode_zero t u.1 m u.2 (hf0_of_not_mem ht_u)]
      simp
    · rw [ite_eq_right hc]
  have h3 : ∀ u ∈ Sf, (if coord u.1 + u.2 • step = l then (modeSum u.1 m u.2).coeff n else 0) =
      ∑ t ∈ T0, (if coord u.1 + u.2 • step = l then (mode t u.1 m u.2).coeff n else 0) := by
    intro u hu
    have hc : coord u.1 + u.2 • step = l := (hSf_mem u).mp hu
    simp only [ite_eq_left hc]
    have hmode_eq : modeSum u.1 m u.2 =
        ∑ t ∈ (hfin u.1 m).toFinset, mode t u.1 m u.2 := by
      show (∑ᶠ t, mode t u.1 m u.2) = _
      refine finsum_eq_sum_of_support_subset _ fun t ht => ?_
      rw [Finset.mem_coe]
      exact (Set.Finite.mem_toFinset _).mpr (fun hf => ht (hmode_zero t u.1 m u.2 hf))
    rw [hmode_eq, hcoeff_sum]
    refine Finset.sum_subset (fun t ht => (hT0_mem t).mpr ⟨u, hu, ht⟩) fun t _ ht => ?_
    rw [hmode_zero t u.1 m u.2 (hf0_of_not_mem ht)]
    simp
  have h4 : ∀ u ∉ Sf, (if coord u.1 + u.2 • step = l then (modeSum u.1 m u.2).coeff n else 0) =
      0 := by
    intro u hu
    rw [ite_eq_right (fun hc => hu ((hSf_mem u).mpr hc))]
  constructor
  · refine (hfib l).subset fun u hu => ?_
    by_contra hc
    have hc' : ¬(coord u.1 + u.2 • step = l) := hc
    simp only [Function.mem_support] at hu
    rw [ite_eq_right hc'] at hu
    exact hu rfl
  · have hsupp_termSum : Function.support
        (fun u : D × ℤ => if coord u.1 + u.2 • step = l then (modeSum u.1 m u.2).coeff n else 0) ⊆
        ↑Sf := by
      intro u hu
      rw [Finset.mem_coe]
      by_contra huSf
      simp only [Function.mem_support] at hu
      exact hu (h4 u huSf)
    have hsupp_out : Function.support (fun t => out t l m n) ⊆ ↑T0 := by
      intro t ht
      rw [Finset.mem_coe]
      by_contra htT0
      exact ht (h2 t htT0)
    calc (∑ᶠ t, out t l m n) = ∑ t ∈ T0, out t l m n :=
          finsum_eq_sum_of_support_subset _ hsupp_out
      _ = ∑ t ∈ T0, ∑ u ∈ Sf,
            (if coord u.1 + u.2 • step = l then (mode t u.1 m u.2).coeff n else 0) :=
          Finset.sum_congr rfl fun t _ => h1 t
      _ = ∑ u ∈ Sf, ∑ t ∈ T0,
            (if coord u.1 + u.2 • step = l then (mode t u.1 m u.2).coeff n else 0) :=
          Finset.sum_comm
      _ = ∑ u ∈ Sf,
            (if coord u.1 + u.2 • step = l then (modeSum u.1 m u.2).coeff n else 0) :=
          Finset.sum_congr rfl fun u hu => (h3 u hu).symm
      _ = ∑ᶠ (u : D × ℤ), (if coord u.1 + u.2 • step = l then (modeSum u.1 m u.2).coeff n else 0) :=
          (finsum_eq_sum_of_support_subset _ hsupp_termSum).symm

end HodgeAtoms
