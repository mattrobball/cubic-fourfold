module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_repr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matched_leg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public section
namespace HodgeAtoms
open QRR Finset
open scoped TensorProduct Classical

/-- A matching sum of Euler stage inputs is the leg expansion in each coordinate. -/
theorem bigJFixed_stage_leg
    {Γ J M H I : Type} {N : ℕ} [AddCommMonoid Γ] [LinearOrder J]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [Ring H] [Algebra ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ →+ ℤ) (hd : ∀ d, Even (degΓ d))
    (b : Module.Basis (Fin N) (Polynomial ℂ) M) (δ : Fin N → ℕ) (bd : Fin N → M)
    (n : ℕ) (z : EulerLoopStage ω degx pos (Fin N →₀ ℂ) n)
    (r : M → Polynomial H)
    (L : EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (hr : ∀ s x, L (stageBasisCoordinates ω degx pos b n s x) =
        ∑ᶠ l : ℤ, (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
          (Polynomial.toLaurent (r x)).coeff l)
    (φ : Module.Basis I ℂ H)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (hD : ∀ m d, (d ≠ 0 ∨ 3 ≤ m+1) → ∀ idx k l,
      D m d idx k l ≠ 0 → Even (∑ i, δ (idx i)))
    {q : ℕ} (ix : Fin q → Σ m : ℕ, Γ × (Fin m → ℕ)) (hi : Function.Injective ix)
    (hs : ∀ u, ¬ ((ix u).1 = 0 ∧ (ix u).2.1 = 0) ∧ ¬ ((ix u).1 = 1 ∧ (ix u).2.1 = 0)) :
    let S := EulerStage ω degx pos n
    let x := fun (l : ℕ) (i : Fin N) =>
      ((Finsupp.basisSingleOne : Module.Basis (Fin N) ℂ (Fin N →₀ ℂ)).baseChange
        S).repr (eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n l z) i
    let T := fun q => eulerStageTwist ω degx pos degΓ q n
    (∀ l i q, T q (x l i) = ((-1 : ℂ) ^ (q * (δ i : ℤ))) • x l i) →
    let raw := bigJFixed_branchValue degΓ ω degx pos b δ bd n z L D
    (∀ y, (¬ (y.1 = 0 ∧ y.2.1 = 0) ∧ ¬ (y.1 = 1 ∧ y.2.1 = 0)) →
      y ∉ Set.range ix → ∀ t, raw y t = 0) →
    let input := fun l : ℤ => L (eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n l z)
    let g := Fin.snoc (α := fun _ => ℕ → S ⊗[ℂ] H)
      (fun u l => -raw (ix u) l) (fun l => input l)
    let coord := fun v j => TensorProduct.rid ℂ (LaurentPolynomial ℂ)
      ((φ.coord j).lTensor (LaurentPolynomial ℂ) (TauCeti.toLaurentTensor ℂ H (r v)))
    let factors := fun (m : ℕ) (k : Fin m → ℕ) (w : Fin m → Fin N) =>
      (List.ofFn fun i => T (∑ a, if a < i then (δ (w a) : ℤ) else 0) (x (k i) (w i))).prod
    let Q := fun d => Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d)
    let a := laurentToEulerStage ω degx pos n
    ∀ (m : ℕ) (d : Γ) (k : Fin m → ℕ) (t : ℕ) (j : I),
    let P := Fin.snoc (α := fun _ => Prop) (fun z => ix z = ⟨m,d,k⟩)
      (m = 1 ∧ d = 0 ∧ ∀ l, k l = t)
    (∑ u, if P u then (φ.baseChange S).repr (g u t) j else 0) =
      ((-1 : ℂ)^(t + ∑ i, k i)) • (Q d * ∑ w : Fin m → Fin N,
        factors m k w * a (bigJFixed_leg δ (fun i => coord (b i)) (fun i => coord (bd i))
          D m d k t w j)) := by
  intro S x T hx raw ho input g coord factors Q a m d k t j P
  let C := fun v => (φ.baseChange S).repr v j
  let out := fun y (l : ℕ) => C (-raw y l)
  let free := fun l : ℕ => C (input l)
  have hg : (fun u => (φ.baseChange S).repr (g u t) j) =
      Fin.snoc (α := fun _ => S) (fun u => out (ix u) t) (free t) := by
    funext u
    refine Fin.lastCases ?_ (fun i => ?_) u <;>
      simp only [g,Fin.snoc_last,Fin.snoc_castSucc] <;> rfl
  have hQ : Q 0 = 1 := by simp [Q,eulerPolyMonomial_zero]
  have h1 (k : Fin 1 → ℕ) (w : Fin 1 → Fin N) : factors 1 k w = x (k 0) (w 0) := by
    simp [factors,List.ofFn_succ,hx]
  have hout (y : Σ m : ℕ, Γ × (Fin m → ℕ)) (hy : ¬ (y.1 = 0 ∧ y.2.1 = 0) ∧ ¬ (y.1 = 1 ∧ y.2.1 = 0))
      (h : y ∉ Set.range ix) (l : ℕ) : out y l = 0 := by
    simp [out,C,ho y hy h]
  simp_rw [fun u => congrFun hg u]
  exact bigJFixed_matched_leg δ (fun i => coord (b i)) (fun i => coord (bd i)) D
    a Q hQ x factors h1 j out free
    (fun l => bigJFixed_free_repr ω degx pos b n r L hr φ _ _)
    (fun m d k t h => bigJFixed_branch_repr ω degx pos degΓ b δ bd n z r L hr φ j D
      m d k t (hd d) (fun idx => hD m d h idx k t) hx)
    ix hi hs hout m d k t

end HodgeAtoms
