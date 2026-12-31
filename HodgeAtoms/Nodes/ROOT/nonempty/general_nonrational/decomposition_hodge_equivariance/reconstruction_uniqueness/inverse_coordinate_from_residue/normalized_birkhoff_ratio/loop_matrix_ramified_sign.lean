module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.LinearCombination
public import HodgeAtoms.Nodes.def.iritani.loop_bulk_substitution
import HodgeAtoms.Nodes.def.iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.def.iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.novikov_coeff_map
public noncomputable section
open TauCeti
open scoped Classical
namespace HodgeAtoms
local notation "𝒮(" p "," e "," A ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "𝕃" => LaurentSeries (LaurentPolynomial ℂ)

/-- Inverting an even matrix and making an even centered substitution
preserve each row's prescribed parity of Laurent exponents. -/
theorem loopMatrix_ramified_sign
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ B : ℝ, {d | e d < B}.Finite)
    (V : K → 𝒮(p,e,LaurentSeries ℂ)) (hV0 : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (hV : ∀ i d m k, (((V i).coeff d).coeff m).coeff k ≠ 0 → (k : ZMod 2) = 0)
    (A Φ Ψ : Matrix K K 𝒮(p,e,𝕃)) (hu : IsUnit A)
    (hs : ∀ i j, IsLoopBulkSubstitution p e V ((Φ * Ring.inverse A) i j) (Ψ i j))
    (i : K) (t : ZMod 2) :
    let coef (a : 𝒮(p,e,𝕃)) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    (∀ r j d m k z, coef (A r j) d m k z ≠ 0 → (k : ZMod 2) = 0) →
    (∀ j d m k z, coef (Φ i j) d m k z ≠ 0 → (k : ZMod 2) = t) →
    ∀ j d m k z, coef (Ψ i j) d m k z ≠ 0 → (k : ZMod 2) = t := by
  intro coef hA hΦ
  let flip (s : ZMod 2) (x : LaurentPolynomial ℂ) := if s = 0 then x else -x
  let sign (x : 𝕃) : 𝕃 :=
    { coeff := fun k => flip k (x.coeff k)
      isPWO_support' := x.isPWO_support'.mono fun k hk h => hk (by simp [flip,h]) }
  have sc (x : 𝕃) (k : ℤ) : (sign x).coeff k = flip k (x.coeff k) := rfl
  have ss (x : 𝕃) : (sign x).support = x.support := by
    ext k
    simp only [HahnSeries.mem_support,sc,flip]
    split <;> simp
  let σ : 𝕃 →+* 𝕃 :=
    { toFun := sign
      map_one' := by
        apply HahnSeries.ext; funext k
        rw [sc,HahnSeries.coeff_one]
        by_cases hk : k = 0 <;> simp [flip,hk]
      map_zero' := by
        apply HahnSeries.ext; funext k
        simp [sc,flip]
      map_add' := by
        intro x y
        apply HahnSeries.ext; funext k
        rw [sc,HahnSeries.coeff_add,HahnSeries.coeff_add,sc,sc]
        unfold flip
        split <;> simp [add_comm]
      map_mul' := by
        intro x y
        apply HahnSeries.ext; funext k
        rw [sc,HahnSeries.coeff_mul,HahnSeries.coeff_mul]
        have hadd (u : ZMod 2) (a b : LaurentPolynomial ℂ) :
            flip u (a + b) = flip u a + flip u b := by
          unfold flip; split <;> simp [add_comm]
        let F : LaurentPolynomial ℂ →+ LaurentPolynomial ℂ :=
          { toFun := flip k, map_zero' := by simp [flip], map_add' := hadd k }
        change F _ = _
        rw [map_sum]
        refine Finset.sum_congr ?_ fun ij hij => ?_
        · ext ij
          simp only [Finset.mem_antidiagonal,ss]
        have hh : ij.1 + ij.2 = k := (Finset.mem_antidiagonal.mp hij).2.2
        dsimp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [sc,sc,← hh,Int.cast_add]
        have hh' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hh' ij.1 with h | h <;> rcases hh' ij.2 with h' | h' <;>
          simp [flip,h,h', show (1 : ZMod 2) + 1 = 0 by decide] }
  obtain ⟨T,hT,_⟩ := novikovSuper_coeff_map p e σ
  have eig (s : ZMod 2) (x : 𝒮(p,e,𝕃)) :
      (∀ d m k z, coef x d m k z ≠ 0 → (k : ZMod 2) = s) ↔
      T x = if s = 0 then x else -x := by
    have hcoeff (d m k) : (((T x).coeff d).coeff m).coeff k =
        flip k (((x.coeff d).coeff m).coeff k) := by rw [hT]; rfl
    constructor
    · intro h
      apply NovikovSeries.ext; intro d
      apply SuperMvPowerSeries.ext; funext m
      apply HahnSeries.ext; funext k
      rw [hcoeff]
      have hz (hh : (k : ZMod 2) ≠ s) : (((x.coeff d).coeff m).coeff k) = 0 := by
        apply LaurentPolynomial.ext
        intro z
        rw [AddMonoidAlgebra.coeff_zero]
        exact Classical.byContradiction fun hn => hh (h d m k z hn)
      by_cases hk : (k : ZMod 2) = s
      · simp only [flip,hk]; split <;> simp
      · simp [flip,hz hk]; split <;> simp [hz hk]
    · intro h d m k z hn
      have hc := hcoeff d m k
      rw [h] at hc
      by_contra hne
      have hcast : ∀ a b : ZMod 2, a ≠ b → (a = 0 ↔ b ≠ 0) := by decide
      have he : coef x d m k z = -coef x d m k z := by
        have he := congrArg (fun a : LaurentPolynomial ℂ => a.coeff z) hc
        by_cases hs : s = 0
        · have hk := mt (hcast _ _ hne).mp (not_not.mpr hs)
          simpa [coef,flip,hk,hs] using he
        · have hk := (hcast _ _ hne).mpr hs
          simpa [coef,flip,hk,hs] using he.symm
      apply hn
      linear_combination he / 2
  have hTA : A.map T = A := by
    refine Matrix.ext fun r j => ?_
    simpa using (eig 0 (A r j)).mp (hA r j)
  have hI := originMatrix_map_inverse p e T (map_zero T) (map_add T) (map_mul T) (map_one T) A hu
  rw [hTA] at hI
  have hP (j : K) := (eig t ((Φ * Ring.inverse A) i j)).mpr (by
    change ((Φ * Ring.inverse A).map T) i j = _
    rw [originMatrix_map_mul p e T (map_zero T) (map_add T) (map_mul T),hI,
      Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.map_apply,fun r => (eig t (Φ i r)).mp (hΦ r)]
    by_cases ht : t = 0
    · simp only [ht,ite_true]
    · simp only [ite_eq_right ht, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => neg_mul (Φ i r) (Ring.inverse A r j))
  let G (s : ZMod 2) : AddSubgroup (LaurentSeries ℂ) :=
    { carrier := {x | ∀ k, x.coeff k ≠ 0 → (k : ZMod 2) = s}
      zero_mem' := by intro k; simp
      add_mem' := by
        intro x y hx hy k hk
        rw [HahnSeries.coeff_add] at hk
        by_cases h : x.coeff k = 0
        · exact hy k (by simpa [h] using hk)
        exact hx k h
      neg_mem' := by intro x hx k hk; exact hx k (by simpa using hk) }
  have hG (u v : ZMod 2) (x y : LaurentSeries ℂ) (hx : x ∈ G u) (hy : y ∈ G v) :
      x * y ∈ G (u+v) := by
    intro k hk
    rw [HahnSeries.coeff_mul] at hk
    obtain ⟨a,ha,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [← (Finset.mem_antidiagonal.mp ha).2.2,Int.cast_add,
      hx _ (left_ne_zero_of_mul hne),hy _ (right_ne_zero_of_mul hne)]
  have h1 : (1 : LaurentSeries ℂ) ∈ G 0 := by
    intro k hk
    by_cases h : k = 0
    · simp [h]
    exact False.elim (hk (by simp [HahnSeries.coeff_one,h]))
  intro j d m k z hn
  obtain ⟨x,y,hxy,hsub⟩ := (isLoopBulkSubstitution_iff ..).mp (hs i j) z
  let deg : D × (K →₀ ℕ) →+ ZMod 2 := 0
  have hv (a : K) (q : D) (n : K →₀ ℕ) :
      ((V a).coeff q).coeff n ∈ G (deg (0,Finsupp.single a 1) - deg (q,n)) := by
    simp only [deg,AddMonoidHom.zero_apply,sub_zero]
    exact hV a q n
  have hx (q : D) (n : K →₀ ℕ) : (x.coeff q).coeff n ∈ G (t - deg (q,n)) := by
    simp only [deg,AddMonoidHom.zero_apply,sub_zero]
    intro l hl
    exact hP j q n l z (by unfold coef; rw [← (hxy q n l).1] ; exact hl)
  have hy := novikovSuperSubstitution_homogeneous hpos hfin hG deg h1 hV0 hv hx hsub d m
  simp only [deg,AddMonoidHom.zero_apply,sub_zero] at hy
  exact hy k ((hxy d m k).2.symm ▸ hn)
end HodgeAtoms
