module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_insert
public section
open CategoryTheory
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
namespace HodgeAtoms
local notation "Poly(" X ")" => Polynomial (OrdinaryCohomologyRing X ℂ)
set_option quotPrecheck false in
local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom
local notation "Laur" => LaurentPolynomial ℂ

/-- A single diagonal on the power inserts the duals in their marked slots.
In each surviving summand the arm test and its corresponding dual have
equal parity, so both ordered words have the same residual test. -/
theorem bigJFixed_slot_sum {n s : ℕ} (u : Fin n ↪ Fin s)
    {I : Type} [Fintype I] (deg : I → ℕ) (d : Fin n → ℕ)
    (R H D : TopCat.{0}) (K : Fin n → TopCat.{0})
    (F : Poly(R) →+* Poly(H)) (G : Poly(R) →+* Poly(D))
    (hf : ∀ p, F (p.map θ(R)) = (F p).map θ(H))
    (hg : ∀ p, G (p.map θ(R)) = (G p).map θ(D))
    (A : ∀ i, Poly(K i)) (B : Fin n → Poly(H))
    (φ : ∀ i, I → Poly(K i)) (δ : Fin n → I → Poly(D))
    (ha : ∀ i, (A i).map θ(K i) = (-1 : ℂ)^d i • A i)
    (hb : ∀ i, (B i).map θ(H) = (-1 : ℂ)^d i • B i)
    (hp : ∀ i j, (φ i j).map θ(K i) = (-1 : ℂ)^deg j • φ i j)
    (hd : ∀ i j, (δ i j).map θ(D) = (-1 : ℂ)^deg j • δ i j)
    (free : Fin s → Poly(R)) (w : Fin s → Poly(H)) (v : (Fin n → I) → Fin s → Poly(D))
    (hw : ∀ i, w (u i) = B i) (hv : ∀ e i, v e (u i) = δ i (e i))
    (hwf : ∀ j, j ∉ Set.range u → w j = F (free j))
    (hvf : ∀ e j, j ∉ Set.range u → v e j = G (free j))
    (eval : Poly(H) → Laur) (arm : ∀ i, Poly(K i) → Laur) (central : Poly(D) → Laur)
    (add : ∀ i x y, arm i (x+y) = arm i x + arm i y)
    (even : ∀ i x, arm i (x.map θ(K i)) = arm i x)
    (cut : ∀ p, eval ((List.ofFn B).prod * F p) =
      ∑ e : Fin n → I, (-1 : ℤ)^(∑ i, deg (e i)) •
        ((∏ i, arm i (A i * φ i (e i))) * central ((List.ofFn fun i => δ i (e i)).prod * G p))) :
    eval (List.ofFn w).prod =
      ∑ e : Fin n → I, (-1 : ℤ)^(∑ i, deg (e i)) •
        ((∏ i, arm i (A i * φ i (e i))) * central (List.ofFn (v e)).prod) := by
  obtain ⟨z,hz⟩ := bigJFixed_slot_parity u d free
  rw [hz F B w hf hb hw hwf,cut]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ∀ i, Even (d i + deg (e i))
  · have parity (i) : (δ i (e i)).map θ(D) = (-1 : ℂ)^d i • δ i (e i) := by
      rw [hd]
      rcases Nat.even_or_odd (d i) with h₁ | h₁ <;>
        rcases Nat.even_or_odd (deg (e i)) with h₂ | h₂
      · rw [h₁.neg_one_pow,h₂.neg_one_pow]
      · exact absurd (h i) (Nat.not_even_iff_odd.mpr (h₁.add_odd h₂))
      · exact absurd (h i) (Nat.not_even_iff_odd.mpr (h₁.add_even h₂))
      · rw [h₁.neg_one_pow,h₂.neg_one_pow]
    rw [hz G (fun i => δ i (e i)) (v e) hg parity (hv e) (hvf e)]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have ho := Nat.not_even_iff_odd.mp hi
    have he := even i (A i * φ i (e i))
    rw [Polynomial.map_mul,ha,hp,smul_mul_assoc,mul_smul_comm,← mul_smul,
      ← pow_add,ho.neg_one_pow,neg_one_smul] at he
    have hzero : arm i 0 = 0 := by simpa using (add i 0 0).symm
    have hsum := add i (-(A i * φ i (e i))) (A i * φ i (e i))
    rw [neg_add_cancel,hzero,he] at hsum
    have hi' : arm i (A i * φ i (e i)) = 0 := by
      have eq : (2 : ℂ) • arm i (A i * φ i (e i)) = 0 := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num,add_smul,one_smul,← hsum]
      exact (smul_eq_zero.mp eq).resolve_left (by norm_num)
    have zero : (∏ j, arm j (A j * φ j (e j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi'
    rw [zero,zero_mul,zero_mul]
end HodgeAtoms
