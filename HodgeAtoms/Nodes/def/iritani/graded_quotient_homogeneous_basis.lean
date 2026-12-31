module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.LinearIndependent.Polynomial
import Mathlib.Tactic

public section

namespace HodgeAtoms

universe u v w

/-- If a degree-two endomorphism `lam` of a graded vector space is injective, the degreewise
restriction map `res` is surjective with kernel the image of `lam` (and injective in degrees 0
and 1), and a homogeneous family lifts a homogeneous basis of the target in the same degrees,
then that family is a basis over `K[X]`. -/
theorem gradedQuotientHomogeneousBasis
    {K : Type u} [Field K]
    {HT : ℕ → Type v} [∀ k, AddCommGroup (HT k)] [∀ k, Module K (HT k)]
    {H : ℕ → Type w} [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
    [Module (Polynomial K) (DirectSum ℕ HT)]
    [IsScalarTower K (Polynomial K) (DirectSum ℕ HT)]
    (lam : ∀ k : ℕ, HT k →ₗ[K] HT (k + 2))
    (res : ∀ k : ℕ, HT k →ₗ[K] H k)
    (hX_smul : ∀ (k : ℕ) (x : HT k),
      (Polynomial.X : Polynomial K) • DirectSum.of HT k x =
        DirectSum.of HT (k + 2) (lam k x))
    (hlam_inj : ∀ k : ℕ, Function.Injective (lam k))
    (hkerRes0 : LinearMap.ker (res 0) = ⊥)
    (hkerRes1 : LinearMap.ker (res 1) = ⊥)
    (hkerRes : ∀ k : ℕ, LinearMap.ker (res (k + 2)) = LinearMap.range (lam k))
    (N : ℕ) (b : Module.Basis (Fin N) K (DirectSum ℕ H)) (deg : Fin N → ℕ)
    (c : Fin N → DirectSum ℕ HT)
    (hb : ∀ a : Fin N, ∃ (x : HT (deg a)) (y : H (deg a)),
      c a = DirectSum.of HT (deg a) x ∧
      b a = DirectSum.of H (deg a) y ∧
      res (deg a) x = y) :
    ∃ β : Module.Basis (Fin N) (Polynomial K) (DirectSum ℕ HT),
      ∀ a : Fin N, β a = c a := by
  classical
  choose xa hy using hb
  choose ya hspec using hy
  have hc_of : ∀ a : Fin N, c a = DirectSum.of HT (deg a) (xa a) :=
    fun a => (hspec a).1
  have hb_of : ∀ a : Fin N, b a = DirectSum.of H (deg a) (ya a) :=
    fun a => (hspec a).2.1
  have hres_ab : ∀ a : Fin N, res (deg a) (xa a) = ya a :=
    fun a => (hspec a).2.2
  let resT : DirectSum ℕ HT →ₗ[K] DirectSum ℕ H :=
    DirectSum.toModule K ℕ (DirectSum ℕ H)
      (fun k => (DirectSum.lof K ℕ H k).comp (res k))
  have resT_of : ∀ (k : ℕ) (x : HT k),
      resT (DirectSum.of HT k x) = DirectSum.of H k (res k x) := by
    intro k x
    have hof : DirectSum.of HT k x = DirectSum.lof K ℕ HT k x := by
      rw [DirectSum.lof_eq_of]
    rw [hof]
    dsimp only [resT]
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of]
  have hc_resT : ∀ a : Fin N, resT (c a) = b a := by
    intro a
    rw [hc_of a, resT_of, hres_ab a, ← hb_of a]
  -- Linear independence over `K`.
  have hc_li_K : LinearIndependent K c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hres_sum : resT (∑ a, g a • c a) = 0 := by rw [hg, map_zero]
    have hres_eq : resT (∑ a, g a • c a) = ∑ a, g a • b a := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, hc_resT a]
    rw [hres_eq] at hres_sum
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) g hres_sum
  -- The action of `X` on homogeneous components.
  have hX_apply : ∀ (y : DirectSum ℕ HT) (j : ℕ),
      ((Polynomial.X : Polynomial K) • y) (j + 2) = lam j (y j) := by
    intro y j
    conv_lhs => rw [← DirectSum.sum_support_of y]
    rw [Finset.smul_sum, DirectSum.sum_apply]
    refine (Finset.sum_eq_single j ?_ ?_).trans ?_
    · intro k _ hkj
      rw [hX_smul k (y k)]
      exact DirectSum.of_eq_of_ne (β := HT) (k + 2) (j + 2) (lam k (y k)) (by omega)
    · intro hj
      have hyj : y j = 0 := by
        by_contra h
        exact hj (DFinsupp.mem_support_iff.mpr h)
      rw [hX_smul j (y j), hyj, map_zero]
      rw [DirectSum.of_eq_same]
    · rw [hX_smul j (y j), DirectSum.of_eq_same]
  have hX_inj : ∀ y : DirectSum ℕ HT,
      (Polynomial.X : Polynomial K) • y = 0 → y = 0 := by
    intro y hy
    apply DirectSum.ext
    intro j
    rw [DirectSum.zero_apply]
    have hlam0 : lam j (y j) = 0 := by
      have h := hX_apply y j
      rw [hy] at h
      simpa using h.symm
    exact hlam_inj j (by simpa using hlam0)
  -- `res` kills the image of `X`.
  have resT_X : ∀ y : DirectSum ℕ HT,
      resT ((Polynomial.X : Polynomial K) • y) = 0 := by
    intro y
    rw [← DirectSum.sum_support_of y]
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hX_smul k (y k), resT_of]
    have hmem : lam k (y k) ∈ LinearMap.range (lam k) :=
      LinearMap.mem_range.mpr ⟨y k, rfl⟩
    rw [← hkerRes k] at hmem
    have hzero : res (k + 2) (lam k (y k)) = 0 := by simpa using hmem
    rw [hzero, map_zero]
  -- Constants act as scalars.
  have C_smul : ∀ (r : K) (z : DirectSum ℕ HT),
      (Polynomial.C r) • z = r • z := by
    intro r z
    rw [Polynomial.C_eq_algebraMap]
    exact IsScalarTower.algebraMap_smul (R := K) (A := Polynomial K)
      (M := DirectSum ℕ HT) r z
  -- Coefficients of a degree-`k` element in a homogeneous basis vanish off degree `k`.
  have hrepr_zero_of_deg_ne : ∀ (k : ℕ) (h : H k) (a : Fin N),
      deg a ≠ k → b.repr (DirectSum.of H k h) a = 0 := by
    intro k h a hne
    let j : ℕ := deg a
    have hjk : j ≠ k := hne
    let g : Fin N → K := fun a' =>
      if deg a' = j then b.repr (DirectSum.of H k h) a' else 0
    have hgsum : ∑ a', g a' • b a' = 0 := by
      apply DirectSum.ext
      intro r
      rw [DirectSum.zero_apply, DirectSum.sum_apply]
      simp_rw [DirectSum.smul_apply]
      by_cases hr : r = j
      · subst r
        have hba_zero : ∀ a' : Fin N, deg a' ≠ j → (b a') j = 0 := by
          intro a' hdeg
          rw [hb_of a', DirectSum.of_eq_of_ne (β := H) (deg a') j (ya a')
            (fun hh => hdeg hh.symm)]
        have hcomp : ∑ a', b.repr (DirectSum.of H k h) a' • (b a') j = 0 := by
          have hsum := congrArg (fun z : DirectSum ℕ H => z j)
            (b.sum_repr (DirectSum.of H k h))
          rw [DirectSum.sum_apply] at hsum
          simp_rw [DirectSum.smul_apply] at hsum
          have hR : (DirectSum.of H k h) j = 0 :=
            DirectSum.of_eq_of_ne (β := H) k j h hjk
          rw [hR] at hsum
          exact hsum
        refine (Finset.sum_congr rfl fun a' _ => ?_).trans hcomp
        dsimp only [g]
        by_cases hdeg : deg a' = j
        · rw [ite_eq_left hdeg]
        · rw [ite_eq_right hdeg, zero_smul, hba_zero a' hdeg, smul_zero]
      · refine Finset.sum_eq_zero fun a' _ => ?_
        dsimp only [g]
        by_cases hdeg : deg a' = j
        · have hbr : (b a') r = 0 := by
            rw [hb_of a', DirectSum.of_eq_of_ne (β := H) (deg a') r (ya a')
              (fun h => hr (h.trans hdeg))]
          rw [ite_eq_left hdeg, hbr, smul_zero]
        · rw [ite_eq_right hdeg, zero_smul]
    have hga : g a = b.repr (DirectSum.of H k h) a := by
      dsimp only [g]
      rw [ite_eq_left rfl]
    have := (Fintype.linearIndependent_iff.mp b.linearIndependent) g hgsum a
    rwa [hga] at this
  let S : Submodule (Polynomial K) (DirectSum ℕ HT) :=
    Submodule.span (Polynomial K) (Set.range c)
  -- Spanning: induction on degree.
  have hmem_of : ∀ (k : ℕ) (x : HT k), DirectSum.of HT k x ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x
      let htot : DirectSum ℕ H := DirectSum.of H k (res k x)
      let coeff : Fin N → K := fun a => b.repr htot a
      let y : DirectSum ℕ HT := ∑ a, coeff a • c a
      have hyS : y ∈ S := by
        refine sum_mem fun a _ => ?_
        have hcS : c a ∈ S := Submodule.subset_span ⟨a, rfl⟩
        have h := S.smul_mem (Polynomial.C (coeff a)) hcS
        rwa [C_smul] at h
      have hy_apply : ∀ r : ℕ, y r = ∑ a, coeff a • (c a) r := by
        intro r
        dsimp only [y]
        rw [DirectSum.sum_apply]
        exact Finset.sum_congr rfl fun a _ =>
          DirectSum.smul_apply (coeff a) (c a) r
      have hy_zero : ∀ r : ℕ, r ≠ k → y r = 0 := by
        intro r hr
        rw [hy_apply r]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hdeg : deg a = k
        · have hcr : (c a) r = 0 := by
            rw [hc_of a]
            exact DirectSum.of_eq_of_ne (β := HT) (deg a) r (xa a) (by omega)
          rw [hcr, smul_zero]
        · have hc0 : coeff a = 0 := by
            dsimp only [coeff, htot]
            exact hrepr_zero_of_deg_ne k (res k x) a hdeg
          rw [hc0, zero_smul]
      have hy_eq : y = DirectSum.of HT k (y k) := by
        apply DirectSum.ext
        intro r
        by_cases hr : r = k
        · subst r
          rw [DirectSum.of_eq_same]
        · rw [hy_zero r hr, DirectSum.of_eq_of_ne (β := HT) k r (y k) hr]
      have hres_y : resT y = DirectSum.of H k (res k x) := by
        dsimp only [y]
        rw [map_sum]
        have h1 : (∑ a, resT (coeff a • c a)) = ∑ a, coeff a • b a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, hc_resT a]
        rw [h1]
        exact b.sum_repr (DirectSum.of H k (res k x))
      have hres_eq : res k (y k) = res k x := by
        apply (DirectSum.of_injective (β := H) k)
        calc
          DirectSum.of H k (res k (y k)) = resT (DirectSum.of HT k (y k)) :=
            (resT_of k (y k)).symm
          _ = resT y := by rw [← hy_eq]
          _ = DirectSum.of H k (res k x) := hres_y
      let z : HT k := x - y k
      have hres_z : res k z = 0 := by
        dsimp only [z]
        rw [map_sub, hres_eq, sub_self]
      by_cases hk0 : k = 0
      · subst k
        have hzmem : z ∈ LinearMap.ker (res 0) := by simpa using hres_z
        rw [hkerRes0] at hzmem
        have hz0 : z = 0 := by simpa using hzmem
        have hxeq : x = y 0 := by
          dsimp only [z] at hz0
          exact sub_eq_zero.mp hz0
        rw [hxeq, ← hy_eq]
        exact hyS
      · by_cases hk1 : k = 1
        · subst k
          have hzmem : z ∈ LinearMap.ker (res 1) := by simpa using hres_z
          rw [hkerRes1] at hzmem
          have hz0 : z = 0 := by simpa using hzmem
          have hxeq : x = y 1 := by
            dsimp only [z] at hz0
            exact sub_eq_zero.mp hz0
          rw [hxeq, ← hy_eq]
          exact hyS
        · obtain ⟨m, hk⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
          subst k
          have hzmem : z ∈ LinearMap.ker (res (m + 2)) := by
            exact (LinearMap.mem_ker).mpr hres_z
          rw [hkerRes m] at hzmem
          obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hzmem
          have hmt : DirectSum.of HT m t ∈ S := ih m (by omega) t
          have hXmem : (Polynomial.X : Polynomial K) • DirectSum.of HT m t ∈ S :=
            S.smul_mem _ hmt
          have hzS : DirectSum.of HT (m + 2) z ∈ S := by
            rw [← ht, ← hX_smul m t]
            exact hXmem
          have hyS' : DirectSum.of HT (m + 2) (y (m + 2)) ∈ S := by
            rw [← hy_eq]
            exact hyS
          have hxzy : x = z + y (m + 2) := by
            dsimp only [z]
            exact (sub_add_cancel x (y (m + 2))).symm
          rw [hxzy]
          have hof_add : DirectSum.of HT (m + 2) (z + y (m + 2)) =
              DirectSum.of HT (m + 2) z + DirectSum.of HT (m + 2) (y (m + 2)) := by
            have h := (DirectSum.lof K ℕ HT (m + 2)).map_add z (y (m + 2))
            simpa only [DirectSum.lof_eq_of] using h
          rw [hof_add]
          exact S.add_mem hzS hyS'
  have hspan : S = ⊤ :=
    le_antisymm le_top (fun y _ => by
      rw [← DirectSum.sum_support_of y]
      exact sum_mem fun k _ => hmem_of k (y k))
  -- Linear independence over `K[X]`.
  have hc_li_P : LinearIndependent (Polynomial K) c := by
    refine LinearIndependent.polynomial hc_li_K ?_ ?_
    · intro x _ hx
      exact hX_inj x hx
    · intro z hz y _ hzy
      rw [Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨r, hr⟩ := hz
      have hrz : resT z = 0 := by
        rw [hzy]
        exact resT_X y
      have hsum_res : resT z = ∑ a, r a • b a := by
        rw [← hr, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, hc_resT a]
      rw [hsum_res] at hrz
      have hr0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) r hrz
      rw [← hr]
      exact Finset.sum_eq_zero fun a _ => by rw [hr0 a, zero_smul]
  let β : Module.Basis (Fin N) (Polynomial K) (DirectSum ℕ HT) :=
    Module.Basis.mk hc_li_P hspan.ge
  refine ⟨β, fun a => ?_⟩
  exact Module.Basis.mk_apply hc_li_P hspan.ge a

end HodgeAtoms
