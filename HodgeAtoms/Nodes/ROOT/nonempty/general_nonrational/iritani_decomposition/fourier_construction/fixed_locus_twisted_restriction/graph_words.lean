module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matched_leg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fibre_choices

public section
namespace HodgeAtoms
open Finset
open scoped Classical

/-- At fixed powers and fixed graph, summing ambient words is equivalent to
summing central words with independent Laurent expansions of the legs. -/
theorem bigJFixed_graph_words {Γ Centre ν : Type} [AddCommMonoid Γ] [AddCommMonoid Centre] [Fintype ν]
    {N : ℕ} (emb : Centre →+ Γ) (δ : Fin N → ℕ)
    (src dual : Fin N → ν → LaurentPolynomial ℂ) (last : ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (corr : ∀ s : ℕ, Centre → (Fin s → ν) → (Fin s → ℕ) → LaurentPolynomial ℂ)
    (m₀ : ℕ) (d₀ : Γ) (j : ℕ) (k : Fin m₀ → ℕ)
    (s : ℕ) (e : Centre) (t : Fin s → ℕ) (σ : Fin m₀ → Fin s) (d : Fin s → Γ)
    {R : Type} [Ring R] [Algebra ℂ R]
    (T : ℤ → R →ₐ[ℂ] R) (ht : ∀ p q, Even (p-q) → T p = T q)
    (Q : Γ → R) (hq : ∀ p d, T p (Q d) = Q d)
    (hm : ∀ d e, Q (d+e) = Q d * Q e) (hc : ∀ d y, Commute (Q d) y) (h0 : Q 0 = 1)
    (a : LaurentPolynomial ℂ →ₐ[ℂ] R) (ha : ∀ p b, T p (a b) = a b)
    (hz : ∀ b y, Commute (a b) y) (x : ℕ → Fin N → R)
    (hsw : ∀ k i l j, x k i * x l j =
      (if Odd (δ i : ℤ) ∧ Odd (δ j : ℤ) then (-1 : ℤ) else 1) • (x l j * x k i))
    (hx : ∀ k i r, T r (x k i) = ((-1 : ℂ) ^ (r * (δ i : ℤ))) • x k i)
    (deg : ν → ℕ) (p : ℕ)
    (hs : ∀ l r, deg r % 2 ≠ δ l % 2 → src l r = 0)
    (hu : ∀ l r, deg r % 2 ≠ δ l % 2 → dual l r = 0)
    (hl : ∀ r, deg r % 2 ≠ p % 2 → last r = 0)
    (hD : ∀ m d, (d ≠ 0 ∨ 3 ≤ m+1) → ∀ idx k l,
      D m d idx k l ≠ 0 → Even (∑ i, δ (idx i))) :
    let factors := fun (m : ℕ) (k : Fin m → ℕ) (w : Fin m → Fin N) =>
      (List.ofFn fun i => T (∑ a, if a < i then (δ (w a) : ℤ) else 0) (x (k i) (w i))).prod
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let ki := fun i a => k (f i a)
    let leg := fun i r =>
      ((-1 : ℂ)^(t i + ∑ a, ki i a)) • (Q (d i) * ∑ w : Fin (L i).card → Fin N,
        factors _ (ki i) w * a (bigJFixed_leg δ src dual D _ (d i) (ki i) (t i) w r))
    (∑ w : Fin m₀ → Fin N, T p (((((m₀.factorial : ℂ)⁻¹ * (-1)^(∑ i, k i)) • Q d₀)) *
      factors _ k w) * a (bigJFixed_labelledTerm emb δ src dual last D corr m₀ d₀ j w k ⟨s,e,t,σ,d⟩)) =
    if (e ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e + ∑ i, d i = d₀ then
      ∑ u : Fin (s+1) → ν, a (last (u (Fin.last s))) *
        T (deg (u (Fin.last s))) (((m₀.factorial : ℂ)⁻¹) •
          ((((s.factorial : ℂ)⁻¹ * (-1)^(∑ i, t i)) • (Q (emb e) * a 1)) *
            ((List.ofFn fun i : Fin s =>
              T (∑ l : Fin s, if l < i then (deg (u l.castSucc) : ℤ) else 0)
                (leg i (u i.castSucc))).prod *
              a (corr (s+1) e u (Fin.snoc (α := fun _ => ℕ) t j)))))
    else 0 := by
  intro factors L f ki leg
  by_cases h : (e ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e + ∑ i, d i = d₀
  · simp only [bigJFixed_labelledTerm_expansion,ite_eq_left h,Finset.smul_sum,map_sum,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    let E := fun i : Fin s => (deg (u i.castSucc) : ℤ)
    let v := fun (i : Fin s) (w : Fin (L i).card → Fin N) => factors _ (ki i) w
    let b := fun (i : Fin s) (w : Fin (L i).card → Fin N) =>
      bigJFixed_leg δ src dual D _ (d i) (ki i) (t i) w (u i.castSucc)
    let Y := fun (i : Fin s) (w : Fin (L i).card → Fin N) =>
      T (∑ j, if j < i then E j else 0)
        (((-1 : ℂ)^(t i + ∑ a, ki i a)) • (Q (d i) * (v i w * a (b i w))))
    have hY (i : Fin s) :
        T (∑ j, if j < i then (deg (u j.castSucc) : ℤ) else 0) (leg i (u i.castSucc)) = ∑ w, Y i w := by
      simp only [leg,mul_sum,Finset.smul_sum,map_sum]
      rfl
    have hprod := bigJFixed_fibre_choices σ Y
    simp_rw [hY]
    rw [hprod]
    simp only [sum_mul,mul_sum,Finset.smul_sum,map_sum]
    refine sum_congr rfl fun w _ => ?_
    let wi := fun i a => w (f i a)
    let W := fun i => ∑ a, (δ (wi i a) : ℤ)
    have hb (i : Fin s) (hn : b i (wi i) ≠ 0) : Even (E i - W i) := by
      have hp := bigJFixed_leg_parity_coord δ src dual D deg hs hu hD _ (d i) (ki i) (t i)
        (wi i) (u i.castSucc) hn
      unfold E W
      rw [← Nat.cast_sum,Int.even_iff]
      omega
    have hlast (hn : last (u (Fin.last s)) ≠ 0) : Even ((p : ℤ) - deg (u (Fin.last s))) := by
      have hp := of_not_not (fun hne => hn (hl _ hne))
      rw [Int.even_iff]
      omega
    have hk : ∑ i, ∑ a, ki i a = ∑ i, k i := by
      rw [← sum_fiberwise univ σ k]
      refine sum_congr rfl fun i _ => ?_
      unfold ki
      rw [← sum_image (f i).injective.injOn,image_orderEmbOfFin_univ]
    exact bigJFixed_graph_scalar T ht Q hq hm hc a ha hz h0 d (fun i => v i (wi i))
      (fun i => ∑ a, ki i a) t (fun i => b i (wi i)) W E hb _ _ _ _ hlast _ _ h.2 _ _ _ _ hk
      (factors _ k w) (bigJFixed_twist_fibres T σ (fun a => δ (w a)) (fun a => x (k a) (w a))
        (fun i j => hsw _ _ _ _) (fun i => hx _ _))
  · simp only [bigJFixed_labelledTerm_expansion,ite_eq_right h,map_zero,mul_zero,sum_const_zero]

end HodgeAtoms
