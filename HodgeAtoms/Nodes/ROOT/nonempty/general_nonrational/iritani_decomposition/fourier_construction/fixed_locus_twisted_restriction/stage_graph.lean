module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_leg
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_words
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matched_corr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_scalar
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.word_helpers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public section
namespace HodgeAtoms
open QRR Finset
open scoped TensorProduct Classical

/-- For one ordered graph with specified ambient powers, equality of its labelled
stage contribution and the sum of the central correlators of matching rows. -/
theorem bigJFixed_stage_graph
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
    (∀ k i l j, x k i * x l j =
      (if Odd (δ i : ℤ) ∧ Odd (δ j : ℤ) then (-1 : ℤ) else 1) • (x l j * x k i)) →
    ∀ {C : Type} [AddCommMonoid C] [Fintype I] (emb : C →+ Γ)
      (deg : I → ℕ) (last : I → LaurentPolynomial ℂ) (p : ℕ),
    (∀ l j, deg j % 2 ≠ δ l % 2 → coord (b l) j = 0) →
    (∀ l j, deg j % 2 ≠ δ l % 2 → coord (bd l) j = 0) →
    (∀ j, deg j % 2 ≠ p % 2 → last j = 0) →
    ∀ (corr : ∀ m : ℕ, C → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
      (m : ℕ) (d₀ : Γ) (j s : ℕ) (e : C) (t : Fin s → ℕ)
      (σ : Fin m → Fin s) (d : Fin s → Γ) (k : Fin m → ℕ),
    let U := fun i => univ.filter fun a => σ a = i
    let f := fun i => (U i).orderEmbOfFin rfl
    let P := fun i => Fin.snoc (α := fun _ => Prop)
      (fun z => ix z = ⟨(U i).card,d i,fun l => k (f i l)⟩)
      ((U i).card = 1 ∧ d i = 0 ∧ ∀ l, σ l = i → k l = t i)
    let wgt := ((s.factorial : ℂ)⁻¹ * (-1)^(∑ i, t i)) • (Q (emb e) * a 1)
    (∑ w : Fin m → Fin N, T p ((((m.factorial : ℂ)⁻¹ * (-1)^(∑ i, k i)) • Q d₀) *
      factors _ k w) * a (bigJFixed_labelledTerm emb δ (fun l => coord (b l))
        (fun l => coord (bd l)) last D (fun m d u => corr m d (fun i => φ (u i)))
        m d₀ j w k ⟨s,e,t,σ,d⟩)) =
    if (e ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e + ∑ i, d i = d₀ then
      ∑ y : I, a (last y) * T (deg y) (((m.factorial : ℂ)⁻¹) •
        (wgt * ∑ h : Fin s → Fin (q+1), if ∀ i, P i (h i) then
          eulerStageCorrelator ω degx pos degΓ corr φ deg n e
            (Fin.snoc (α := fun _ => S ⊗[ℂ] H) (fun i => g (h i) (t i)) (1 ⊗ₜ[ℂ] φ y))
            (Fin.snoc (α := fun _ => ℕ) t j) else 0))
    else 0 := by
  intro S x T hx raw ho input g coord factors Q a hsw C _ _ emb deg last p hb hu hl corr
    m d₀ j s e t σ d k U f P wgt
  have hq (p : ℤ) (d : Γ) : T p (Q d) = Q d := by
    unfold Q T
    rw [eulerStageTwist_eulerPolyMonomial_zero, ((hd d).mul_left p).neg_one_zpow,one_smul]
  have hm (d e : Γ) : Q (d+e) = Q d * Q e := by
    unfold Q
    rw [← map_mul,eulerPolyMonomial_mul,zero_add]
  have hc (d : Γ) (y : S) : Commute (Q d) y := by
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective (I := novikovFiltration ω degx pos n) y
    exact (show Commute (eulerPolyMonomial Γ degx 0 d) v from
      eulerPolyMonomial_zero_commute degx d v).map (Ideal.Quotient.mk (novikovFiltration ω degx pos n))
  have h0 : Q 0 = 1 := by simp [Q,eulerPolyMonomial_zero]
  refine (bigJFixed_graph_words emb δ (fun l => coord (b l)) (fun l => coord (bd l)) last D
    (fun m d u => corr m d (fun i => φ (u i))) m d₀ j k s e t σ d T
    (bigJFixed_stage_twist_even ω degx pos degΓ n) Q hq hm hc h0 a
    (fun p => eulerStageTwist_laurentToEulerStage ω degx pos degΓ p n)
    (commute_laurentToEulerStage ω degx pos n) x hsw hx deg p hb hu hl hD).trans ?_
  refine if_ctx_congr Iff.rfl (fun _ => ?_) (fun _ => rfl)
  let F : I → S →+ S := fun y => {
    toFun := fun v => a (last y) * T (deg y) (((m.factorial : ℂ)⁻¹) • (wgt * v))
    map_zero' := by simp
    map_add' := by intros; simp only [mul_add,smul_add,map_add] }
  refine Eq.trans ?_ (bigJFixed_matched_corr ω degx pos degΓ n φ deg corr e s
    (Fin.snoc (α := fun _ => ℕ) t j) (fun i u => g u (t i)) P F).symm
  refine sum_congr rfl fun u _ => ?_
  let c := a (corr (s+1) e (fun i => φ (u i)) (Fin.snoc (α := fun _ => ℕ) t j))
  refine congrArg (F (u (Fin.last s))) (congrArg (· * c)
    (congrArg List.prod (congrArg List.ofFn ?_)))
  funext i
  refine congrArg (T (∑ l : Fin s, if l < i then (deg (u l.castSucc) : ℤ) else 0)) ?_
  have eq : (∀ l, σ l = i → k l = t i) = (∀ l, k (f i l) = t i) := by
    apply propext
    constructor
    · exact fun h l => h _ (mem_filter.mp (orderEmbOfFin_mem (U i) rfl l)).2
    · intro h l hl
      have hmem : l ∈ univ.image (f i) := by
        unfold f
        rw [image_orderEmbOfFin_univ]
        exact mem_filter.mpr ⟨mem_univ _,hl⟩
      obtain ⟨b,_,rfl⟩ := mem_image.mp hmem
      exact h b
  symm
  unfold P
  rw [eq]
  exact bigJFixed_stage_leg ω degx pos degΓ hd b δ bd n z r L hr φ D hD ix hi hs
    hx ho (U i).card (d i) (fun l => k (f i l)) (t i) (u i.castSucc)

end HodgeAtoms
