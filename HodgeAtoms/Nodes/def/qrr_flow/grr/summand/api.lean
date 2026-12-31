module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.summand
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.summand
import HodgeAtoms.Nodes.«def».qrr_flow.splittings
import HodgeAtoms.Nodes.«def».qrr_flow.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR


/-- Expand a single summand. -/
theorem qrrFlowGRRSummand_eq (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ) (j l : ℕ) (α : W) :
    let D : ℕ := TopologicalSpace.dim F.over.left
    -- the constants `c λ⁻ᵏ`
    let s : ℂ → ℕ → Polynomial (Polynomial ℂ) := fun c κ =>
      Polynomial.C (Polynomial.monomial κ c)
    let C := fun n (d : effectiveNumericalCurveClasses F.over.hom) (k : Fin n → ℕ) =>
      (qrrFlowTwistedCorrelator F W hW V n k).2 d
    qrrFlowGRRSummand F hW V φ deg n d w k o q j l α =
    s (twistParameter α (l + j - 1) * (bernoulli j : ℂ) / (j.factorial : ℂ)) (l + j - 1) *
            (C (n + 2) d (Fin.cons (α := fun _ => ℕ) j (Fin.snoc (α := fun _ => ℕ) k q))
                (Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F (V α) l)
                  (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i)) (φ o))) -
              (∑ r : Fin n, if 1 ≤ k r + j then
                C (n + 1) d (Fin.snoc (α := fun _ => ℕ) (Function.update k r (k r + j - 1)) q)
                  (Fin.snoc (α := fun _ => CohomologyRing F)
                    (Function.update (fun i => φ (w i)) r
                      (bundleChernCharacter F (V α) l * φ (w r))) (φ o)) else 0) -
              (if 1 ≤ q + j then
                C (n + 1) d (Fin.snoc (α := fun _ => ℕ) k (q + j - 1))
                  (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i))
                    (bundleChernCharacter F (V α) l * φ o)) else 0) +
              ∑ᶠ dd ∈ {dd : effectiveNumericalCurveClasses F.over.hom ×
                  effectiveNumericalCurveClasses F.over.hom | dd.1 + dd.2 = d},
                ∑ m ∈ Finset.range (j - 1), (-1 : ℤ) ^ m • ∑ S : Finset (Fin n),
                  (-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) S Sᶜ •
                  ∑ e : I, (-1 : ℤ) ^ deg e •
                    (C (S.card + 1) dd.1
                      (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m)
                      (Fin.snoc (α := fun _ => CohomologyRing F)
                        (fun i => φ (w (S.orderEmbOfFin rfl i))) (φ e)) *
                    ∑ r ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (D + 1),
                      s ((-1) ^ r * (r.factorial : ℂ)⁻¹) p * Polynomial.X ^ r *
                      C (Sᶜ.card + 2) dd.2
                        (Fin.cons (α := fun _ => ℕ) (j - 2 - m) (Fin.snoc (α := fun _ => ℕ)
                          (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q))
                        (Fin.cons (α := fun _ => CohomologyRing F)
                          (bundleChernCharacter F (V α) l *
                            (((twistExponent F V) ^ r).coeff p * dualVectors F φ e))
                          (Fin.snoc (α := fun _ => CohomologyRing F)
                            (fun i => φ (w (Sᶜ.orderEmbOfFin rfl i))) (φ o))))) := by
  rfl

/-- The inner monomial forces Todd order at most p+1 for inverse degree p. -/
theorem qrrFlowGRRSummand_coeff (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ) (j l : ℕ) (α : W)
    (r p : ℕ) (hj : p + 2 ≤ j) :
    ((qrrFlowGRRSummand F hW V φ deg n d w k o q j l α).coeff r).coeff p = 0 := by
  unfold qrrFlowGRRSummand
  dsimp only
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun t ht => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  have hne : l + j - 1 ≠ t.1 := by omega
  simp [Polynomial.coeff_monomial, hne]

/-- Descendant bounds on the finitely many possible components give a uniform
Todd cutoff, independent of either coefficient and of the bundle degree. -/
theorem qrrFlowGRRTail (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ) :
    ∃ B : ℕ, ∀ j, B ≤ j → ∀ l (α : W),
      qrrFlowGRRSummand F hW V φ deg n d w k o q j l α = 0 := by
  classical
  obtain ⟨sp, hsp, _⟩ := qrr_exists_splittings F
  choose b hb using qrrFlowTwistedCorrelator_snd_bound F W hW V
  let E := effectiveNumericalCurveClasses F.structureMap
  let A (i : ℕ) (dd : E × E) := max (b i dd.1) (b i dd.2)
  let T (i : ℕ) := max (b i d) ((sp d).sup (A i))
  let B := (Finset.range (n+3)).sup T
  have hT (i : ℕ) (hi : i ≤ n+2) : T i ≤ B :=
    Finset.le_sup (f := T) (Finset.mem_range.mpr (by omega))
  have hz {i : ℕ} {e : E} (he : b i e ≤ B) (u : Fin i → ℕ) (x : Fin i)
      (hx : B < u x) (a : Fin i → CohomologyRing F) :
      (qrrFlowTwistedCorrelator F W hW V i u).2 e a = 0 :=
    hb i e u a ((he.trans_lt hx).trans_le
      (Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)))
  have hd (i : ℕ) (hi : i ≤ n+2) : b i d ≤ B := (le_max_left _ _).trans (hT i hi)
  refine ⟨2 * B + 3, ?_⟩
  intro j hj l α
  unfold qrrFlowGRRSummand
  dsimp only
  apply mul_eq_zero_of_right
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (zero_add (0 : Polynomial (Polynomial ℂ)))
  · refine Eq.trans (congrArg₂ (· - ·) ?_ ?_) (sub_zero (0 : Polynomial (Polynomial ℂ)))
    · refine Eq.trans (congrArg₂ (· - ·) ?_ ?_) (sub_zero (0 : Polynomial (Polynomial ℂ)))
      · apply hz (hd (n+2) le_rfl) _ 0
        rw [Fin.cons_zero]
        omega
      · refine Finset.sum_eq_zero fun i _ => ?_
        split
        · apply hz (hd (n+1) (by omega)) _ i.castSucc
          rw [Fin.snoc_castSucc, Function.update_self]
          omega
        · rfl
    · split
      · apply hz (hd (n+1) (by omega)) _ (Fin.last n)
        rw [Fin.snoc_last]
        omega
      · rfl
  · have vanish {X : Type} (s : Set X) (f : X → Polynomial (Polynomial ℂ))
        (h : ∀ x ∈ s, f x = 0) : ∑ᶠ x ∈ s, f x = 0 :=
      (finsum_mem_congr (g := fun _ => 0) rfl h).trans (finsum_mem_zero s)
    apply vanish
    intro dd hdd
    refine Finset.sum_eq_zero fun m _ => ?_
    have hmem : dd ∈ sp d := (hsp d dd).mpr hdd
    have bound (i : ℕ) (hi : i ≤ n+2) : A i dd ≤ B :=
      (Finset.le_sup (f := A i) hmem).trans ((le_max_right _ _).trans (hT i hi))
    apply smul_eq_zero_of_right
    refine Finset.sum_eq_zero fun S _ => ?_
    apply smul_eq_zero_of_right
    refine Finset.sum_eq_zero fun e _ => ?_
    apply smul_eq_zero_of_right
    have hc (S : Finset (Fin n)) : S.card ≤ n := by simpa using S.card_le_univ
    by_cases h : B < m
    · apply mul_eq_zero_of_left
      have h₁ := hc S
      apply hz (le_trans (le_max_left _ _) (bound (S.card+1) (by omega))) _ (Fin.last S.card)
      rwa [Fin.snoc_last]
    · apply mul_eq_zero_of_right
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun p _ => ?_
      apply mul_eq_zero_of_right
      have h₂ := hc Sᶜ
      apply hz (le_trans (le_max_right _ _) (bound (Sᶜ.card+2) (by omega))) _ 0
      rw [Fin.cons_zero]
      omega

end HodgeAtoms
