module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.product_antidiagonals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public noncomputable section
open TauCeti
open scoped Classical
namespace HodgeAtoms
set_option quotPrecheck false
local notation "ℙ" => PowerSeries (LaurentSeries ℂ)
local notation "𝒮(" p "," e ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id ℙ ℙ)) _ e

/-- In the curve group, extending coefficients by zero gives a single
finite convolution indexed by the right-hand monomial and exponent. -/
theorem rpow_product_coefficient
    {J L : Type} [LinearOrder J] [AddCommGroup L]
    (p : J → ZMod 2) (D : AddSubmonoid L) (e : D →+ ℝ)
    (x y : 𝒮(p,e))
    (hy : ∀ d m, (y.coeff d).coeff m = PowerSeries.C (PowerSeries.coeff 0 ((y.coeff d).coeff m)))
    (d : D) (m : J →₀ ℕ) (k : ℤ) (n : ℕ) (hm : OddSquarefree p m) :
    let get (a : 𝒮(p,e)) (t : ℕ) (l : L × ℤ) (u : J →₀ ℕ) : ℂ :=
      if h : l.1 ∈ D then (PowerSeries.coeff t ((a.coeff ⟨l.1,h⟩).coeff u)).coeff l.2 else 0
    let term (s : (L × ℤ) × (J →₀ ℕ)) := if s.2 ≤ m then
      (-1 : ℂ) ^ koszulExponent p (m - s.2) s.2 *
        (get x n ((d.1,k) - s.1) (m - s.2) * get y 0 s.1 s.2) else 0
    Function.HasFiniteSupport term ∧
      (PowerSeries.coeff n (((x * y).coeff d).coeff m)).coeff k = ∑ᶠ s, term s := by
  intro get term
  let I := (D × D) × (J →₀ ℕ) × (J →₀ ℕ)
  let X (q : I) := PowerSeries.coeff n ((x.coeff q.1.1).coeff q.2.1)
  let Y (q : I) := PowerSeries.coeff 0 ((y.coeff q.1.2).coeff q.2.2)
  let T : Finset I := (NovikovSeries.finite_setOf_add_eq x y d).toFinset ×ˢ
    Finset.HasAntidiagonal.antidiagonal m
  let U (q : I) := Finset.antidiagonal (X q).isPWO_support (Y q).isPWO_support k
  let f (w : Σ _ : I, ℤ × ℤ) := ((w.1.1.2.val,w.2.2),w.1.2.2)
  have hmemb (q : I) (r : ℤ × ℤ) :
      (⟨q,r⟩ : Σ _ : I, ℤ × ℤ) ∈ T.sigma U ↔
      ((q.1.1 + q.1.2 = d ∧ x.coeff q.1.1 ≠ 0 ∧ y.coeff q.1.2 ≠ 0) ∧
        q.2.1 + q.2.2 = m) ∧
        ((X q).coeff r.1 ≠ 0 ∧ (Y q).coeff r.2 ≠ 0 ∧ r.1 + r.2 = k) := by
    refine Finset.mem_sigma.trans (and_congr ?_ ?_)
    · exact Finset.mem_product.trans
        (and_congr (Set.Finite.mem_toFinset _) Finset.HasAntidiagonal.mem_antidiagonal)
    · exact Finset.mem_antidiagonal
  have hi : Set.InjOn f ↑(T.sigma U) := by
    rintro ⟨⟨⟨d₁,d₂⟩,u,v⟩,a,b⟩ h ⟨⟨⟨d₃,d₄⟩,w,t⟩,c,g⟩ h' he
    obtain ⟨⟨⟨hd,-⟩,hu⟩,-,-,ha⟩ := (hmemb _ _).mp h
    obtain ⟨⟨⟨hd',-⟩,hw⟩,-,-,hc⟩ := (hmemb _ _).mp h'
    have h₂ : d₂ = d₄ := Subtype.ext (congrArg (fun x => x.1.1) he)
    have hb : b = g := congrArg (fun x => x.1.2) he
    have hv : v = t := congrArg Prod.snd he
    subst d₄ g t
    have : d₁ = d₃ := add_right_cancel (hd.trans hd'.symm)
    have : u = w := add_right_cancel (hu.trans hw.symm)
    have : a = c := add_right_cancel (ha.trans hc.symm)
    subst d₃ w c
    rfl
  have hsub : Function.support term ⊆ ↑((T.sigma U).image f) := by
    rintro ⟨⟨l,z⟩,u⟩ h
    change term ((l,z),u) ≠ 0 at h
    by_cases hu : u ≤ m
    · by_cases hl : l ∈ D
      · by_cases hd : d.val - l ∈ D
        · let d₁ : D := ⟨d.val - l,hd⟩
          let d₂ : D := ⟨l,hl⟩
          let q : I := ((d₁,d₂),m-u,u)
          have hxy : (-1 : ℂ) ^ koszulExponent p (m-u) u *
              ((X q).coeff (k-z) * (Y q).coeff z) ≠ 0 := by
            simpa only [term, hu, ite_true, get, Prod.mk_sub_mk, dite_eq_left hd, dite_eq_left hl] using h
          have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy).2).1
          have hy' := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy).2).2
          refine Finset.mem_image.mpr ⟨⟨q,k-z,z⟩, (hmemb _ _).mpr
            ⟨⟨⟨Subtype.ext (sub_add_cancel _ _), ?_, ?_⟩, tsub_add_cancel_of_le hu⟩,
              hx, hy', sub_add_cancel _ _⟩, rfl⟩
          · intro h0
            exact hx (by simp [X, h0])
          · intro h0
            exact hy' (by simp [Y, h0])
        · exact (h (by simp [term, get, hd])).elim
      · exact (h (by simp [term, get, hl])).elim
    · exact (h (by simp [term,hu])).elim
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image hi, Finset.sum_sigma,
    rpow_product_antidiagonals p D e x y hy d m k n hm, Finset.sum_product]
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => ?_
  rw [Set.Finite.mem_toFinset] at hq
  have hd := hq.1
  have hmr := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
  rw [HahnSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have hk := (Finset.mem_antidiagonal.mp hab).2.2
  have hle : r.2 ≤ m := by rw [← hmr]; exact le_add_self
  have hdm : (d.val,k) - (q.2.val,ab.2) = (q.1.val,ab.1) := by
    rw [← hd, ← hk, AddSubmonoid.coe_add, Prod.mk_sub_mk, add_sub_cancel_right,
      add_sub_cancel_right]
  have hmu : m - r.2 = r.1 := by rw [← hmr, add_tsub_cancel_right]
  simp only [term, f, hle, ite_true, hdm, hmu, get, dite_eq_left q.1.property, dite_eq_left q.2.property]

end HodgeAtoms
