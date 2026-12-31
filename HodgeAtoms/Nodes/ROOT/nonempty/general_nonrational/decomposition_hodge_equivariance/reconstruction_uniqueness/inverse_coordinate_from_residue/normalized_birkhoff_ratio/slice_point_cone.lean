module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_pole_cone
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Data.Finsupp.Weight

public noncomputable section
open AlgebraicGeometry TauCeti
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A translated point with positive Laurent origin has a finite decomposition
cone. A signed polynomial column has finite admissible triples even with its own poles. -/
theorem slice_point_cone
    (Y : SmoothProjectiveComplexVariety)
    {Λ J I : Type} [AddCommGroup Λ] [LinearOrder J] [Fintype J] [Fintype I]
    (p : J → ZMod 2) (D : AddSubmonoid Λ) (E : Λ →+ ℝ)
    (hpos : ∀ x : D, x ≠ 0 → 0 < E x.val)
    (hfin : ∀ B : ℝ, {x : D | E x.val < B}.Finite)
    (ex : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hmem : ∀ d, (ex d).1 ∈ D) (hfib : ∀ x : Λ, {d | (ex d).1 = x}.Finite)
    (h0 : ∀ d, (ex d).1 = 0 → (ex d).2 = 0)
    (φ : I → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    let e := E.comp D.subtype
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    ∀ (u : I → 𝒮(p,e,LaurentSeries ℂ)),
    (∀ i k, k ≤ 0 → (((u i).coeff 0).coeff 0).coeff k = 0) →
    let τ (l : Λ × ℤ) (m : J →₀ ℕ) : H :=
      if h : l.1 ∈ D then ∑ i, ((((u i).coeff ⟨l.1,h⟩).coeff m).coeff l.2) • φ i else 0
    ∃ A : AddSubmonoid ((Λ × ℤ) × (J →₀ ℕ)),
      (∀ x, {d | ex d = x}.Finite) ∧
      (∀ d, (ex d, 0) ∈ A) ∧
      (∀ x ∈ A, {fs : List ((Λ × ℤ) × (J →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite) ∧
      (∀ l m, (l, m) ∉ A → τ l m = 0) ∧ τ 0 0 = 0 ∧
      ∀ (Ψ : I → 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) (δ : I → ℕ)
        (v : Λ × ℤ → (J →₀ ℕ) → Polynomial H),
      (∀ l m n, (v l m).coeff n = ∑ i,
        (if h : l.1 ∈ D then (-1 : ℂ) ^ (oddDegree p m * δ i) *
          ((((Ψ i).coeff ⟨l.1,h⟩).coeff m).coeff l.2).coeff n else 0) • φ i) →
      ∀ l m, {s : effectiveNumericalCurveClasses Y.structureMap ×
          ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)) |
        v s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0) ∧
        (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := by
  intro e H u hu τ
  let ρ := E.coprod ((Nat.castAddMonoidHom ℝ).comp (Finsupp.degree : (J →₀ ℕ) →+ ℕ))
  have hE (l : Λ) (hl : l ∈ D) (hn : l ≠ 0) : 0 < E l :=
    hpos ⟨l,hl⟩ fun he => hn (congrArg Subtype.val he)
  have hρ (l : Λ) (m : J →₀ ℕ) (hl : l ∈ D) (hn : l ≠ 0 ∨ m ≠ 0) :
      0 < ρ (l,m) := by
    change 0 < E l + (m.degree : ℝ)
    by_cases hz : l = 0
    · have hd := Nat.pos_of_ne_zero (fun h => hn.resolve_left (not_not.mpr hz)
        ((Finsupp.degree_eq_zero_iff m).mp h))
      rw [hz, map_zero, zero_add]
      exact_mod_cast hd
    exact add_pos_of_pos_of_nonneg (hE l hl hz) (Nat.cast_nonneg _)
  have hρfin (B : ℝ) : {x : Λ × (J →₀ ℕ) | x.1 ∈ D ∧ ρ x ≤ B}.Finite := by
    obtain ⟨N,hN⟩ := exists_nat_gt B
    refine (((hfin (B+1)).image Subtype.val).prod
      (Finsupp.finite_of_degree_le (σ := J) N)).subset ?_
    rintro ⟨l,m⟩ ⟨hl,hle⟩
    change E l + (m.degree : ℝ) ≤ B at hle
    have he : 0 ≤ E l := by
      by_cases hz : l = 0
      · simp [hz]
      exact (hE l hl hz).le
    refine Set.mem_prod.mpr ⟨⟨⟨l,hl⟩, ?_,rfl⟩, ?_⟩
    · change E l < B + 1
      linarith [Nat.cast_nonneg (α := ℝ) m.degree]
    · have h : (m.degree : ℝ) ≤ N := by linarith
      exact_mod_cast h
  let bound (l : Λ) (m : J →₀ ℕ) : ℕ :=
    if l = 0 ∧ m = 0 then 0 else
      max ((hfib l).toFinset.sup fun d => (-(ex d).2).toNat)
        (if h : l ∈ D then Finset.univ.sup fun i =>
          (-(((u i).coeff ⟨l,h⟩).coeff m).order).toNat else 0)
  have hb : bound 0 0 = 0 := by simp [bound]
  have hex (d) : -(bound (ex d).1 0 : ℤ) ≤ (ex d).2 := by
    by_cases hz : (ex d).1 = 0
    · rw [h0 d hz]; simp
    have hm : d ∈ (hfib (ex d).1).toFinset := (Set.Finite.mem_toFinset _).mpr rfl
    have h : (-(ex d).2).toNat ≤ bound (ex d).1 0 := by
      unfold bound
      rw [ite_eq_right (fun hh => hz hh.1)]
      exact le_max_of_le_left (Finset.le_sup (f := fun r => (-(ex r).2).toNat) hm)
    omega
  have hoff (l : Λ × ℤ) (m : J →₀ ℕ) (hl : l.1 ∉ D) : τ l m = 0 := by simp [τ,hl]
  have origin (k : ℤ) (hk : k ≤ 0) : τ (0,k) 0 = 0 := by
    simp only [τ, dite_eq_left D.zero_mem]
    exact Finset.sum_eq_zero fun i _ => by
      change (((u i).coeff 0).coeff 0).coeff k • φ i = 0
      rw [hu i k hk, zero_smul]
  have hlow (l : Λ) (m : J →₀ ℕ) (k : ℤ) (hk : k < -(bound l m : ℤ)) : τ (l,k) m = 0 := by
    by_cases hl : l ∈ D
    case neg => exact hoff _ _ hl
    by_cases hz : l = 0 ∧ m = 0
    · rw [hz.1,hz.2]; exact origin k (by omega)
    simp only [τ, dite_eq_left hl]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : (-(((u i).coeff ⟨l,hl⟩).coeff m).order).toNat ≤ bound l m := by
      unfold bound
      rw [ite_eq_right hz, dite_eq_left hl]
      exact le_max_of_le_right (Finset.le_sup
        (f := fun a => (-(((u a).coeff ⟨l,hl⟩).coeff m).order).toNat) (Finset.mem_univ i))
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]
  have hf (x : Λ × ℤ) : {d | ex d = x}.Finite :=
    (hfib x.1).subset fun _ h => congrArg Prod.fst h
  obtain ⟨A,_,hA,_,_,hbound,_⟩ :=
    exists_poleConeSubmonoid D ρ hρ hρfin bound hb (fun _ _ => 0)
  refine ⟨A,hf,fun d => hbound _ (hmem d) _ _ (hex d),hA,?_,origin 0 le_rfl,?_⟩
  · rintro ⟨l,k⟩ m h
    by_cases hl : l ∈ D
    · exact hlow l m k (lt_of_not_ge fun he => h (hbound l hl k m he))
    exact hoff _ _ hl
  intro Ψ δ v hv l m
  have hv0 (x : Λ × ℤ) (n : J →₀ ℕ) (hx : x.1 ∉ D) : v x n = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro w
    simp [hv,hx]
  refine finite_admissible_of_pole_cone Y ex D ρ hρ hρfin bound hb hf hmem hex τ
    hoff hlow (origin 0 le_rfl) v hv0 ?_ l m
  intro x n
  by_cases hx : x ∈ D
  case neg => exact ⟨0, fun k _ => hv0 (x,k) n hx⟩
  let lo := Finset.univ.sup fun i => (-(((Ψ i).coeff ⟨x,hx⟩).coeff n).order).toNat
  refine ⟨-(lo : ℤ), fun k hk => ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro w
  rw [hv, Polynomial.coeff_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : (-(((Ψ i).coeff ⟨x,hx⟩).coeff n).order).toNat ≤ lo :=
    Finset.le_sup (f := fun a => (-(((Ψ a).coeff ⟨x,hx⟩).coeff n).order).toNat) (Finset.mem_univ i)
  have hz : (((Ψ i).coeff ⟨x,hx⟩).coeff n).coeff k = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  simp [hx,hz]
end HodgeAtoms
