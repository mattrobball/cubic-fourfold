module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_interior
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms
open QRR
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "pb(" p ")" => ((fun {X X' : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ X') =>
  show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
    ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom) p)
local notation "gr(" X "," d ")" => DirectSum.summand ℂ (cohomologyPart X) d
open CategoryTheory.Limits

local notation "Laur" => LaurentPolynomial ℂ
local notation "Poly(" X ")" => Polynomial (OrdinaryCohomologyRing X ℂ)
local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom

/-- Apply a single power diagonal to the paired words of the arm product.
The product evaluation takes tests in forward order and basis elements
in reverse order. The central duals return to their occupied slots. -/
theorem bigJFixed_power_words (F : SmoothProjectiveComplexVariety)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (d : I → ℕ) (hφ : ∀ i, φ i ∈ gr(F,d i)) :
    let Y : ℕ → SmoothProjectiveComplexVariety := fun k =>
      @SmoothProjectiveComplexVariety.mk (schemePower F.over k).left
        (schemePower_projective_integral F k).1 (schemePower F.over k).hom
        (by
          have := schemePower_smoothOfRelativeDimension F.over (TopologicalSpace.dim F.over.left) k
          exact SmoothOfRelativeDimension.smooth (k * TopologicalSpace.dim F.over.left) _)
        (schemePower_projective_integral F k).2.2.1
    let π := fun k (i : Fin k) => (Over.homMk (WidePullback.π (fun _ : Fin k => F.over.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F.over k ⟶ F.over)
    ∀ n : ℕ, ∃ c : Module.Basis (Fin (n+1) → I) ℂ (CohomologyRing (Y (n+1))),
    (∀ v, c v ∈ gr(Y (n+1), ∑ i, d (v i))) ∧
    ∀ (L R : SmoothProjectiveComplexVariety)
      (a : L.over ⟶ (Y (n+1)).over) (b : R.over ⟶ (Y (n+1)).over)
      {s : ℕ} (u : Fin (n+1) ↪ Fin s) (q : Fin (n+1) → ℕ)
      (H D : TopCat.{0}) (K : Fin (n+1) → TopCat.{0})
      (r : ∀ i, C(K i,ComplexPoint F.over))
      (J : Polynomial (CohomologyRing L) →+* Poly(H))
      (P : Polynomial (CohomologyRing R) →+* Poly(H))
      (G : Polynomial (CohomologyRing R) →+* Poly(D))
      (A : ∀ i, Poly(K i)) (B : Fin (n+1) → Polynomial (CohomologyRing L))
      (free : Fin s → Polynomial (CohomologyRing R)) (w : Fin s → Poly(H))
      (v : (Fin (n+1) → I) → Fin s → Poly(D))
      (eval : Poly(H) → Laur) (arm : ∀ i, Poly(K i) → Laur)
      (central : Poly(D) → Laur) (total : Polynomial (CohomologyRing L) → Laur),
    let φK := fun i j => Polynomial.C (ordinaryCohomologyPullback ℂ (r i) (φ j))
    let φL := fun i j => Polynomial.C (pb(a) (pb(π (n+1) i) (φ j)))
    let δ := fun i j => G (Polynomial.C (pb(b) (pb(π (n+1) i) (dualVectors F φ j))))
    (∀ p, P (p.map θ(ComplexPoint R.over)) = (P p).map θ(H)) →
    (∀ p, G (p.map θ(ComplexPoint R.over)) = (G p).map θ(D)) →
    (∀ i, (A i).map θ(K i) = (-1 : ℂ)^q i • A i) →
    (∀ i, (J (B i)).map θ(H) = (-1 : ℂ)^q i • J (B i)) →
    (∀ i, w (u i) = J (B i)) → (∀ e i, v e (u i) = δ i (e i)) →
    (∀ j, j ∉ Set.range u → w j = P (free j)) →
    (∀ e j, j ∉ Set.range u → v e j = G (free j)) →
    (∀ i x y, arm i (x+y) = arm i x + arm i y) →
    (∀ i x, arm i (x.map θ(K i)) = arm i x) →
    (∀ e : Fin (n+1) → I,
      total ((List.ofFn B).prod * (List.ofFn fun i => φL i (e i)).reverse.prod) =
        ∏ i, arm i (A i * φK i (e i))) →
    (∀ p, eval (J (List.ofFn B).prod * P p) =
      ∑ e, (-1 : ℤ)^(∑ i, d (e i)) •
        (total ((List.ofFn B).prod * Polynomial.C (pb(a) (c e))) *
          central (G (Polynomial.C (pb(b) (dualVectors (Y (n+1)) c e)) * p)))) →
    eval (List.ofFn w).prod = ∑ e : Fin (n+1) → I, (-1 : ℤ)^(∑ i, d (e i)) •
      ((∏ i, arm i (A i * φK i (e i))) * central (List.ofFn (v e)).prod) := by
  intro Y π n
  obtain ⟨c,hc⟩ := bigJFixed_power_basis F φ d hφ n
  refine ⟨c,fun e => (hc e).2.1,?_⟩
  intro L R a b s u q H D K r J P G A B free w v eval arm central total φK φL δ
    hp hg ha hb hw hv hwf hvf add even prod cut
  let θY : CohomologyRing F →ₗ[ℂ] CohomologyRing F :=
    (ordinaryCohomologyParity (ComplexPoint F.over)).toLinearMap
  have hθ : ∀ n, ∀ z ∈ DirectSum.summand ℂ (cohomologyPart F) n,
      θY z = (-1 : ℂ)^n • z := by
    intro n z hz
    rw [DirectSum.summand_def] at hz
    obtain ⟨w,rfl⟩ := hz
    exact ordinaryCohomologyParity_of (ComplexPoint F.over) n w
  have constParity {Z : Type} [TopologicalSpace Z] (g : C(Z, ComplexPoint F.over)) (z : CohomologyRing F)
      (n : ℕ) (hz : θY z = (-1 : ℂ)^n • z) :
      (Polynomial.C (ordinaryCohomologyPullback ℂ g z)).map θ(Z) =
        (-1 : ℂ)^n • Polynomial.C (ordinaryCohomologyPullback ℂ g z) := by
    have h0 : (Polynomial.C z).map θ(ComplexPoint F.over) = (-1 : ℂ)^n • Polynomial.C z := by
      rw [Polynomial.map_C, show θ(ComplexPoint F.over) z = _ from hz]
      exact map_smul (Polynomial.CAlgHom (R := ℂ) (A := CohomologyRing F)) _ _
    have hh := (bigJFixed_polynomial_pull_parity g _).2 n h0
    rw [Polynomial.map_C] at hh
    exact hh
  refine bigJFixed_slot_sum u d q (TopCat.of (ComplexPoint R.over)) H D K P G hp hg A
    (J ∘ B) φK δ ha hb (fun i j => constParity (r i) _ _ (hθ _ _ (hφ j))) ?_
    free w v hw hv hwf hvf eval arm central add even ?_
  · intro i j
    unfold δ
    rw [← hg]
    have h₁ : (Polynomial.C (pb(π (n+1) i) (dualVectors F φ j))).map
        θ(ComplexPoint (Y (n+1)).over) = (-1 : ℂ)^d j •
          Polynomial.C (pb(π (n+1) i) (dualVectors F φ j)) :=
      constParity (Z := ComplexPoint (Y (n+1)).over) (complexAnalytification.map (π (n+1) i)).hom _ _
        (dualVectors_parity hθ φ d hφ j)
    have h₂ := (bigJFixed_polynomial_pull_parity (X := ComplexPoint R.over)
      (Y := ComplexPoint (Y (n+1)).over) (complexAnalytification.map b).hom _).2 _ h₁
    erw [Polynomial.map_C] at h₂
    refine (congrArg G h₂).trans ?_
    have sign (p : Polynomial (CohomologyRing R)) :
        G ((-1 : ℂ)^d j • p) = (-1 : ℂ)^d j • G p := by
      rcases Nat.even_or_odd (d j) with h | h
      · rw [h.neg_one_pow,one_smul,one_smul]
      · rw [h.neg_one_pow]
        have aux {M : Type} [AddCommMonoid M] [Module ℂ M] (x : M) :
            (-1 : ℂ) • x + x = 0 := by
          simpa only [add_smul,one_smul] using
            (show ((-1 : ℂ) + 1) • x = 0 by rw [neg_add_cancel,zero_smul])
        exact add_right_cancel (show G ((-1 : ℂ) • p) + G p = (-1 : ℂ) • G p + G p by
          rw [← map_add,aux,map_zero,aux])
    exact sign _
  · intro p
    rw [← List.map_ofFn,← map_list_prod,cut]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(hc e).1,(hc e).2.2,← prod e]
    simp only [map_mul,map_list_prod,List.map_reverse,List.map_ofFn,Function.comp_def,φL,δ,π]
    rfl
end HodgeAtoms
