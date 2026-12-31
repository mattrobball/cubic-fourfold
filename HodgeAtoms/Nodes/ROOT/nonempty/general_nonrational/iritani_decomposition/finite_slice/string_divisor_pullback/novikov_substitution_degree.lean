module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.laurent
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
public import Mathlib.Analysis.Complex.Basic

public noncomputable section

namespace HodgeAtoms

open TauCeti
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- Substitution in the Novikov super power series ring preserves weighted homogeneity with
Laurent exponent weight `-2`: if the substituted variables and the source series vanish off the
weighted degree support, then so does the substituted series. -/
theorem novikovSuperSubstitution_weight_zero
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β : D, β ≠ 0 → 0 < energy β)
    (hfin : ∀ C : ℝ, {d : D | energy d < C}.Finite)
    (gr : D →+ ℤ) (wK : K → ℤ)
    (_hpar : ∀ j : K, ((wK j : ℤ) : ZMod 2) = par j)
    {V : K → NovikovSeries
      (SuperMvPowerSeries par (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy}
    (hV0 : ∀ i : K, ((V i).coeff 0).coeff 0 = 0)
    (hVd : ∀ (i : K) (d : D) (n : K →₀ ℕ) (k : ℤ),
      gr d - 2 * k + n.sum (fun j m => (m : ℤ) * wK j) ≠ wK i →
        (((V i).coeff d).coeff n).coeff k = 0)
    {f out : NovikovSeries
      (SuperMvPowerSeries par (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy}
    {δ : ℤ}
    (hfd : ∀ (d : D) (n : K →₀ ℕ) (k : ℤ),
      gr d - 2 * k + n.sum (fun j m => (m : ℤ) * wK j) ≠ δ →
        ((f.coeff d).coeff n).coeff k = 0)
    (hsub : NovikovSuperSubstitution par energy V f out) :
    ∀ (d : D) (n : K →₀ ℕ) (k : ℤ),
      gr d - 2 * k + n.sum (fun j m => (m : ℤ) * wK j) ≠ δ →
        ((out.coeff d).coeff n).coeff k = 0 := by
  classical
  obtain ⟨G, hGm, h1, hGmul⟩ := laurentSeries_grading_exists
  let bulk : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun n => n.sum fun j m => (m : ℤ) * wK j
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b => Finsupp.sum_add_index'
        (fun _ => by rw [Nat.cast_zero, zero_mul])
        fun _ _ _ => by rw [Nat.cast_add, add_mul] }
  let deg : D × (K →₀ ℕ) →+ ℤ := gr.coprod bulk
  have hdeg : ∀ (d : D) (n : K →₀ ℕ),
      deg (d, n) = gr d + n.sum (fun j m => (m : ℤ) * wK j) := fun _ _ => rfl
  have hVmem : ∀ (a : K) (d : D) (n : K →₀ ℕ),
      ((V a).coeff d).coeff n ∈ G (wK a - deg (d, n)) := by
    intro a d n
    rw [hGm]
    intro k hk
    have heq : gr d - 2 * k + n.sum (fun j m => (m : ℤ) * wK j) = wK a := by
      by_contra hne
      exact hk (hVd a d n k hne)
    have hd := hdeg d n
    linarith
  have hfmem : ∀ (d : D) (n : K →₀ ℕ),
      (f.coeff d).coeff n ∈ G (δ - deg (d, n)) := by
    intro d n
    rw [hGm]
    intro k hk
    have heq : gr d - 2 * k + n.sum (fun j m => (m : ℤ) * wK j) = δ := by
      by_contra hne
      exact hk (hfd d n k hne)
    have hd := hdeg d n
    linarith
  have hdeg_single : ∀ a : K, deg (0, Finsupp.single a 1) = wK a := by
    intro a
    rw [hdeg, map_zero, zero_add,
      Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul])]
    simp
  have hVmem' : ∀ (a : K) (d : D) (n : K →₀ ℕ),
      ((V a).coeff d).coeff n ∈ G (deg (0, Finsupp.single a 1) - deg (d, n)) := by
    intro a d n
    rw [hdeg_single a]
    exact hVmem a d n
  have hout := novikovSuperSubstitution_homogeneous hpos hfin hGmul deg h1 hV0 hVmem' hfmem hsub
  intro d n k hne
  have hmem := hout d n
  rw [hGm] at hmem
  by_contra hk
  have hk' := hmem k hk
  have hd := hdeg d n
  exact hne (by linarith)

/-- In `ZMod 2` every element is its own negative. -/
theorem zmod2_neg_eq_self (x : ZMod 2) : -x = x := by
  revert x; decide

/-- The integer `2` vanishes in `ZMod 2`. -/
theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by
  decide

/-- The ramification stride times the Laurent variable degree is `-2`. -/
theorem du_mul_stride (r : ℕ) (hr : 2 ≤ r) :
    (if Even (r : ℤ) then (-2 : ℤ) else -1) *
      ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1)) = -2 := by
  have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hr1 : ((r : ℤ) - 1) ≠ 0 := by omega
  rw [ramificationIndex_natCast (r : ℤ) hrZ]
  split_ifs with he
  · have hdiv : ((r : ℤ) - 1) / ((r : ℤ) - 1) = 1 := by
      have h : ((r : ℤ) - 1) = (1 : ℤ) * ((r : ℤ) - 1) := by ring
      exact Int.ediv_eq_of_eq_mul_left hr1 h
    rw [hdiv]
    ring
  · have hdiv : (2 * ((r : ℤ) - 1)) / ((r : ℤ) - 1) = 2 := by
      exact Int.ediv_eq_of_eq_mul_left hr1 (by ring : 2 * ((r : ℤ) - 1) = 2 * ((r : ℤ) - 1))
    rw [hdiv]
    ring

/-- A homogeneous substitution into a Novikov super series preserves weighted degree and parity
when the weights are congruent to the variable parities modulo two. -/
theorem novikovSuperSubstitution_homogeneous_degree
    {D K I : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K] [Fintype I]
    {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β : D, β ≠ 0 → 0 < energy β)
    (hfin : ∀ C : ℝ, {d : D | energy d < C}.Finite)
    (gr : D →+ ℤ) (hgrEven : ∀ d, Even (gr d))
    (du stride : ℤ) (hdu : du * stride = -2)
    (c : K → ℕ)
    (hpar : ∀ j : K, ((2 - (c j : ℤ) : ℤ) : ZMod 2) = par j)
    {V : K → NovikovSeries
      (SuperMvPowerSeries par (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy}
    (hV0 : ∀ i : K, ((V i).coeff 0).coeff 0 = 0)
    (hVd : ∀ (i : K) (d : D) (n : K →₀ ℕ) (k : ℤ),
      (((V i).coeff d).coeff n).coeff k ≠ 0 →
      gr d + du * (stride * k) + n.sum (fun j m => (m : ℤ) * (2 - (c j : ℤ))) =
        2 - (c i : ℤ))
    {f out : I → NovikovSeries
      (SuperMvPowerSeries par (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy}
    (q : I → ℕ)
    (hfd : ∀ (i : I) (d : D) (n : K →₀ ℕ) (k : ℤ),
      gr d - 2 * k + n.sum (fun j m => (m : ℤ) * (2 - (c j : ℤ))) ≠ 2 - (q i : ℤ) →
      (((f i).coeff d).coeff n).coeff k = 0)
    (hsub : ∀ i : I, NovikovSuperSubstitution par energy V (f i) (out i)) :
    ∀ (i : I) (d : D) (n : K →₀ ℕ) (k : ℤ),
      (((out i).coeff d).coeff n).coeff k ≠ 0 →
      gr d + du * (stride * k) + n.sum (fun j m => (m : ℤ) * (2 - (c j : ℤ))) =
        2 - (q i : ℤ) ∧
      n.sum (fun j m => (m : ZMod 2) * (c j : ZMod 2)) = (q i : ZMod 2) := by
  classical
  have hVdW : ∀ (a : K) (d : D) (n : K →₀ ℕ) (k : ℤ),
      gr d - 2 * k + n.sum (fun j m => (m : ℤ) * (2 - (c j : ℤ))) ≠ (2 - (c a : ℤ)) →
      (((V a).coeff d).coeff n).coeff k = 0 := by
    intro a d n k hne
    by_contra hk
    have h1 := hVd a d n k hk
    apply hne
    have hduk : du * (stride * k) = -2 * k := by
      calc du * (stride * k) = (du * stride) * k := by ring
        _ = -2 * k := by rw [hdu]
    linarith
  have hpar' : ∀ j : K, (((2 - (c j : ℤ)) : ℤ) : ZMod 2) = par j := hpar
  intro i d n k hout
  have houtW := novikovSuperSubstitution_weight_zero hpos hfin gr (fun j => 2 - (c j : ℤ)) hpar' hV0 hVdW
    (hfd i) (hsub i)
  have hdeg0 : gr d - 2 * k + n.sum (fun j m => (m : ℤ) * (2 - (c j : ℤ))) = 2 - (q i : ℤ) := by
    by_contra hne
    exact hout (houtW d n k hne)
  have hduk : du * (stride * k) = -2 * k := by
    calc du * (stride * k) = (du * stride) * k := by ring
      _ = -2 * k := by rw [hdu]
  refine ⟨?_, ?_⟩
  · linarith
  · have hgrZ : ((gr d : ℤ) : ZMod 2) = 0 := by
      rcases hgrEven d with ⟨m, hm⟩
      rw [hm]
      have h2m : ((m + m : ℤ) : ZMod 2) = (2 : ZMod 2) * (m : ZMod 2) := by
        push_cast; ring
      rw [h2m, zmod2_two_eq_zero, zero_mul]
    have hsumZ : ((n.sum (fun j m => (m : ℤ) * (2 - (c j : ℤ))) : ℤ) : ZMod 2) =
        n.sum (fun j m => (m : ZMod 2) * (c j : ZMod 2)) := by
      rw [Finsupp.sum, Finsupp.sum]
      push_cast [zmod2_two_eq_zero, zmod2_neg_eq_self]
      simp only [zero_sub, zmod2_neg_eq_self]
    have hcast := congrArg (fun z : ℤ => (z : ZMod 2)) hdeg0
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      hgrZ, hsumZ, zmod2_two_eq_zero, zero_mul, zero_sub, zero_add, zmod2_neg_eq_self] at hcast
    exact hcast

end HodgeAtoms
