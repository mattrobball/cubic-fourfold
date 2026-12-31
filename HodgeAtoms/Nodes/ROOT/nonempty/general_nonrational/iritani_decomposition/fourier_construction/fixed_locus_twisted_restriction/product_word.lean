module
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

/-- Reverse the basis word against the forward insertion word. At each
step the head insertion crosses the entire tail evaluation. Evenness of
that evaluation removes the parity twist without any sign assumption on
the individual basis elements. -/
theorem bigJFixed_product_word {m : ℕ} (K : Fin m → TopCat.{0})
    (A B : ∀ i, Poly(K i)) (d : Fin m → ℕ)
    (a : ∀ i, Poly(K i) → Laur) (last : Laur)
    (L : ∀ k, (Fin k → Fin m) → TopCat.{0})
    (X Y : ∀ k e, Fin (k+1) → Poly(L k e))
    (ev : ∀ k e, Poly(L k e) → Laur)
    (base : ∀ e, ev 0 e (X 0 e 0 * Y 0 e 0) = last)
    (even : ∀ k e p, ev k e (p.map θ(L k e)) = ev k e p)
    (step : ∀ k (e : Fin (k+1) → Fin m),
      let t := fun i : Fin k => e i.succ
      ∃ (P : Poly(L k t) →+* Poly(L (k+1) e)) (Q : Poly(K (e 0)) →+* Poly(L (k+1) e)),
        (∀ p, (P p).map θ(L (k+1) e) = P (p.map θ(L k t))) ∧
        (Q (A (e 0))).map θ(L (k+1) e) = (-1 : ℂ)^d (e 0) • Q (A (e 0)) ∧
        X (k+1) e 0 = Q (A (e 0)) ∧ Y (k+1) e 0 = Q (B (e 0)) ∧
        (∀ i : Fin (k+1), X (k+1) e i.succ = P (X k t i)) ∧
        (∀ i : Fin (k+1), Y (k+1) e i.succ = P (Y k t i)) ∧
        ∀ p q, ev (k+1) e (P p * Q q) = ev k t p * a (e 0) q)
    (k : ℕ) (e : Fin k → Fin m) :
    ev k e ((List.ofFn (X k e)).prod * (List.ofFn (Y k e)).reverse.prod) =
      (∏ i, a (e i) (A (e i) * B (e i))) * last := by
  induction k with
  | zero =>
    simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.prod_nil,mul_one,base,Fin.prod_univ_zero,one_mul]
  | succ k ih =>
    let t (i : Fin k) := e i.succ
    obtain ⟨P,Q,hp,hq,hx,hy,hx',hy',hev⟩ := step k e
    have ex : (fun i : Fin (k+1) => X (k+1) e i.succ) = P ∘ X k t := funext hx'
    have ey : (fun i : Fin (k+1) => Y (k+1) e i.succ) = P ∘ Y k t := funext hy'
    let p := (List.ofFn (X k t)).prod * (List.ofFn (Y k t)).reverse.prod
    have middle : ev (k+1) e (Q (A (e 0)) * P p * Q (B (e 0))) =
        ev k t p * a (e 0) (A (e 0) * B (e 0)) := by
      rw [bigJFixed_polynomial_comm _ _ _ _ hq,mul_assoc,← map_mul,hp]
      split
      · exact hev _ _
      · rw [hev,even]
    rw [List.ofFn_succ (f := X (k+1) e),List.ofFn_succ (f := Y (k+1) e),ex,ey,
      List.prod_cons,List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one,
      ← List.map_ofFn,← List.map_ofFn,← List.map_reverse,← map_list_prod,← map_list_prod,hx,hy,
      ← mul_assoc,mul_assoc (Q _) (P _) (P _),← map_mul,middle,Fin.prod_univ_succ]
    change ev k t p * _ = _ * _
    rw [show ev k t p = _ from ih t, mul_comm _ (a (e 0) _),← mul_assoc]
end HodgeAtoms
