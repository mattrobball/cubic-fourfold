module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_initial
public section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

/-- Contract a single product diagonal against the central coordinates
and the free-slot indicator, preserving the individual smoothing signs. -/
theorem bigJFixed_product_metric {n s : ℕ}
    {ν : Type} [Fintype ν] (u : Fin n ↪ Fin s)
    {K M A : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommMonoid A]
    (free : Finset (Fin s)) (k₀ : Fin s → ℕ) (j : ℕ)
    (ψ : Fin (s+1) → Module.End K M) (D : Fin s → Module.End K M)
    (units : Fin s → (Module.End K M)ˣ)
    (nil : ∀ i ∉ free, IsNilpotent (ψ i.castSucc))
    (z : A →+ M) (test : M →+ Laur) (V : A)
    (inv : ℕ) (deg : ν → ℕ) (E : ν → ν → Laur)
    (arm : (Fin s → ℕ) → Fin n → ν → Laur)
    (occupied : (Fin s → ℕ) → Fin n → ν → Laur)
    (leg : Fin s → ℕ → ν → Laur) (last : ν → Laur)
    (T : (Fin s → ℕ) → (Fin (s+1) → ν) → Laur)
    (hocc : ∀ t l r, occupied t l r = (-1 : Laur)^(t (u l)+1) *
      ∑ i, (-1 : Laur)^deg i * E i r * arm t l i)
    (ev : (Fin s → ℕ) → Laur)
    (Z : (Fin s → ℕ) → (Fin n → ν) → Laur)
    (hZ : ∀ t (w : Fin n → ν),
      (∏ i ∈ free, if t i = k₀ i then (1 : Laur) else 0) * Z t w =
      ∑ v : Fin (s+1) → ν, (∏ l, E (w l) (v (u l).castSucc)) *
        (∏ i ∈ (Finset.univ.map u)ᶜ, leg i (t i) (v i.castSucc)) *
        last (v (Fin.last s)) * T t v)
    (cut : ∀ t, ev t = ∑ w : Fin n → ν, ((-1 : ℤ)^(∑ l, deg (w l))) •
      ((∏ l, (-1 : Laur)^(t (u l)+1) * arm t l (w l)) * Z t w))
    {m : ℕ} (σ : Fin m → Fin s) (k : Fin m → ℕ) (mark : Fin m → Module.End K M)
    (hf : free = (Finset.univ.map u)ᶜ)
    (scalar : M →+ Laur) :
    let R := Module.End K M
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let c := fun a => if σ a ∈ free then (1 : R) else mark a ^ k a
    (∀ x, test x = ((-1 : ℂ)^inv) • scalar ((List.ofFn c).prod x)) →
    (∀ t : Fin s → ℕ,
      let b := fun i : Fin n => (-1 : R) ^ (t (u i) + 1) *
        (↑(units (u i) ^ (-(t (u i) : ℤ) - 1)) : R)
      let p := (List.ofFn fun i => ψ i ^ Fin.snoc (α := fun _ => ℕ) t j i).prod
      ∃ (A : Submonoid R) (_ : IsMulCommutative A), (∀ a, c a ∈ A) ∧
        (∀ i, b i ∈ A) ∧ (∀ i, D (u i) ∈ A) ∧ p ∈ A ∧
        ev t = scalar (((List.ofFn fun i : Fin n => b i *
          (List.ofFn fun a : Fin (L (u i)).card =>
            mark ((L (u i)).orderEmbOfFin rfl a) ^ k ((L (u i)).orderEmbOfFin rfl a)).reverse.prod).prod *
          ((List.ofFn fun i => D (u i)).prod * p)) (z V))) →
    bigJFixed_towerFunctional free k₀ j ψ D units nil z test V =
      ∑ᶠ t : Fin s → ℕ, ((-1 : ℂ)^inv) • ∑ v : Fin (s+1) → ν,
        (∏ l, occupied t l (v (u l).castSucc)) *
        (∏ i ∈ (Finset.univ.map u)ᶜ, leg i (t i) (v i.castSucc)) *
        last (v (Fin.last s)) * T t v := by
  intro R L c htest initial
  let ind := fun t : Fin s → ℕ => ∏ i ∈ free, if t i = k₀ i then (1 : Laur) else 0
  apply (bigJFixed_towerFunctional_eq_iff free k₀ j ψ D units nil z test V _).mpr
  refine finsum_congr fun t => ?_
  have ini :
      test (((List.ofFn fun i =>
        ψ i ^ (Fin.snoc (α := fun _ => ℕ) t j i)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k₀ i then (1 : Module.End K M) else 0)
          else (-1 : Module.End K M) ^ (t i + 1) * D i *
            (↑(units i ^ (-(t i : ℤ) - 1)) : Module.End K M)).prod) (z V)) =
      ((-1 : ℂ)^inv) • (ind t * ev t) := by
    obtain ⟨P,hP,hc,hb,hd,hp,ht⟩ := initial t
    let _ := hP
    have eq := bigJFixed_suffix_initial σ u free hf mark ψ D units k k₀ t j P hc hb hd hp
    rw [htest]
    apply congrArg (((-1 : ℂ)^inv) • ·)
    rw [← mul_apply_eq_comp,eq]
    by_cases h : ∀ i ∈ free, t i = k₀ i
    · have one : ind t = 1 := Finset.prod_eq_one fun i hi => ite_eq_left (h i hi)
      rw [ite_eq_left h,one,one_mul,ht]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i,hi,hne⟩ := h
      have zero : ind t = 0 := Finset.prod_eq_zero hi (ite_eq_right hne)
      rw [zero,zero_mul,LinearMap.zero_apply,map_zero]
  refine ini.trans (congrArg (((-1 : ℂ)^inv) • ·) ?_)
  let P := fun l r => ((-1 : ℤ)^deg r) • ((-1 : Laur)^(t (u l)+1) * arm t l r)
  have hp (l r) : (∑ i, P l i * E i r) = occupied t l r := by
    rw [hocc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    ac_rfl
  have expand : ind t * ev t = ∑ w : Fin n → ν, (∏ l, P l (w l)) * (ind t * Z t w) := by
    rw [cut,Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [P,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  rw [expand]
  simp only [ind,hZ,← hp,Fintype.prod_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  simp only [mul_assoc]
end HodgeAtoms
