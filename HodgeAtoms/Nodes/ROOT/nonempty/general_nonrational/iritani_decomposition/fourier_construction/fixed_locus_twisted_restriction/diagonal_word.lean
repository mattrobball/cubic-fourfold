module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp

public section
open AlgebraicTopology.Singular
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ
local notation "Poly(" A ")" => Polynomial (OrdinaryCohomologyRing A ℂ)
set_option quotPrecheck false in
local notation "pb(" f ")" => (ordinaryCohomologyPullback ℂ f).toRingHom

/-- Apply the interior diagonal to the coarse evaluation words. The right
target records all central marks and later arms, and its distinguished
projection agrees with the next central mark on the coarse tail. -/
theorem bigJFixed_diagonal_word {F W R H D : TopCat.{0}} {n s : ℕ}
    {I : Type} [Fintype I] (deg : I → ℕ) (u : Fin n ↪ Fin s)
    (v : List I) (l : Fin n) (hl : l.val = v.length)
    (L : Fin n → TopCat.{0}) (r : C(W,R)) (a : C(W,L l)) (b : C(R,F))
    (h : C(H,W)) (g : C(D,R)) (cH : Fin s → C(H,F)) (cD : Fin s → C(D,F))
    (p : Fin s → C(R,F))
    (hcH : ∀ i, cH i = (p i).comp (r.comp h))
    (hcD : ∀ i, cD i = (p i).comp g) (hc : cD (u l) = b.comp g)
    (A : ∀ j, Poly(L j)) (x : Fin n → Poly(H)) (y : Fin n → Poly(D))
    (hx : x l = (A l).map pb(a.comp h))
    (hxy : ∀ j, l < j → ∃ q : C(R,L j),
      x j = (A j).map pb(q.comp (r.comp h)) ∧ y j = (A j).map pb(q.comp g))
    (free : Fin s → Poly(F)) (dual : I → OrdinaryCohomologyRing F ℂ)
    (ev : Poly(H) → Laur) (tail : Poly(D) → Laur) (arm : I → Laur)
    (diag : ∀ P Q : Poly(R),
      ev ((P.map pb(r) * (A l).map pb(a) * Q.map pb(r)).map pb(h)) =
        ∑ i, (-1 : ℤ)^deg i • (arm i *
          tail ((P * Polynomial.C (ordinaryCohomologyPullback ℂ b (dual i)) * Q).map pb(g)))) :
    let wordH := Function.extend u
      (fun j => v[j.val]?.elim (x j) (fun i =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (cH (u j)) (dual i))))
      (fun i => (free i).map pb(cH i))
    let wordD := fun i => Function.extend u
      (fun j => (v ++ [i])[j.val]?.elim (y j) (fun z =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (cD (u j)) (dual z))))
      (fun j => (free j).map pb(cD j))
    ev (List.ofFn wordH).prod =
      ∑ i, (-1 : ℤ)^deg i • (arm i * tail (List.ofFn (wordD i)).prod) := by
  intro wordH wordD
  let J := (Polynomial.mapRingHom pb(h)).comp (Polynomial.mapRingHom pb(r))
  let G := Polynomial.mapRingHom pb(g)
  have comp {X Y Z : TopCat.{0}} (f : C(X,Y)) (k : C(Y,Z)) (w : Poly(Z)) :
      w.map pb(k.comp f) = (w.map pb(k)).map pb(f) := by
    rw [Polynomial.map_map]
    exact congrArg (fun t => w.map t) (RingHom.ext fun z => ordinaryCohomologyPullback_comp f k z)
  have pair {Z : TopCat.{0}} (q : C(R,Z)) (w : Poly(Z)) :
      w.map pb(q.comp (r.comp h)) = J (w.map pb(q)) ∧
        w.map pb(q.comp g) = G (w.map pb(q)) := by
    rw [comp,comp h r,comp g q]
    exact ⟨rfl,rfl⟩
  refine bigJFixed_slot_word u v l hl J G
    (fun i => (free i).map pb(cH i)) (fun i => (free i).map pb(cD i)) x y
    (fun j i => Polynomial.C (ordinaryCohomologyPullback ℂ (cH (u j)) (dual i)))
    (fun j i => Polynomial.C (ordinaryCohomologyPullback ℂ (cD (u j)) (dual i)))
    ev (fun i z => (-1 : ℤ)^deg i • (arm i * tail z)) ?_ ?_ ?_ ?_
  · intro j _
    rw [hcH, hcD]
    exact ⟨_,pair (p j) (free j)⟩
  · intro j hj
    obtain ⟨q,h₁,h₂⟩ := hxy j hj
    rw [h₁,h₂]
    exact ⟨_,pair q (A j)⟩
  · intro j _ i
    rw [hcH,hcD]
    have hh := pair (p (u j)) (Polynomial.C (dual i))
    simp only [Polynomial.map_C] at hh
    exact ⟨_,hh⟩
  · intro P Q
    rw [hx,comp h a,hc]
    simp only [ordinaryCohomologyPullback_comp]
    have eq := diag P Q
    simp only [Polynomial.map_mul,Polynomial.map_C] at eq
    exact eq

end HodgeAtoms
