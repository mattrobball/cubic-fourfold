module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis_words
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical BigOperators

namespace HodgeAtoms

/-- The normalized bulk coefficient with two distinguished insertions and one family of
background insertions, written as a sum over all index words divided by the symmetry. -/
theorem twoInsertion_symmetrization
    {I R H : Type*} [Fintype I] [LinearOrder I] [Ring R] [Algebra ℂ R]
    [AddCommGroup H] [Module ℂ H]
    (ϑ : I → ℤ) (x u v : I → R) (odd : I → Bool)
    (hodd : ∀ i, odd i = true ↔ Odd (ϑ i))
    (hx : ∀ i j, x i * x j = superSwapSign ϑ i j • (x j * x i))
    (ψ : R →ₗ[ℂ] ℂ) (b : I → H)
    (n : ℕ) (K : List H → ℂ)
    (hK : ∃ M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 2) => H) ℂ,
      ∀ w : Fin (n + 2) → H, M w = K (List.ofFn w))
    (ε : Bool → Bool → ℕ → ℂ) :
    ∑ i, ∑ j, ∑ P ∈ bulkMonomials I n,
      ε (odd i) (odd j) (P.toMultiset.toList.countP odd) *
        (ψ (u i * v j * superMonomial x P) *
          (descendantBulkCoefficient odd P (fun w => K (b i :: b j :: w.map b)) : ℂ)) =
    ((n.factorial : ℂ)⁻¹) •
      ∑ g : Fin (n + 2) → I,
        (ε (odd (g 0)) (odd (g (Fin.succ 0)))
            ((List.ofFn fun r : Fin n => odd (g (Fin.succ (Fin.succ r)))).countP id) *
          (-1 : ℂ) ^
            (((List.ofFn fun r : Fin n => odd (g (Fin.succ (Fin.succ r)))).countP id) *
              (((List.ofFn fun r : Fin n => odd (g (Fin.succ (Fin.succ r)))).countP id) - 1) / 2) *
          ψ ((List.ofFn fun r : Fin (n + 2) =>
            (Fin.cons u (Fin.cons v (fun _ : Fin n => x)) : Fin (n + 2) → I → R) r (g r)).prod)) •
        (hK.choose) (fun r => b (g r)) := by
  let M := hK.choose
  have hM := hK.choose_spec
  -- the one-monomial, two-distinguished-index identity
  have hstep : ∀ (i j : I) (P : I →₀ ℕ),
      ψ (u i * v j * superMonomial x P) *
          (descendantBulkCoefficient odd P (fun w => K (b i :: b j :: w.map b)) : ℂ) =
        ((P.toMultiset.toList.length.factorial : ℂ)⁻¹) *
          ∑ w ∈ P.toMultiset.toList.permutations.toFinset,
            ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2) *
              ψ (u i * v j * (w.map x).prod)) *
              K (b i :: b j :: w.map b) := by
    intro i j P
    let ψ' : R →ₗ[ℂ] ℂ := ψ.comp (LinearMap.mulLeft ℂ (u i * v j))
    have h := superMonomial_smul_bulkCoefficient ϑ x odd hodd hx ψ' P
      (fun w => K (b i :: b j :: w.map b))
    have hleft : ψ' (superMonomial x P) =
        ψ (u i * v j * superMonomial x P) := rfl
    have hright : ∀ w : List I, ψ' ((w.map x).prod) =
        ψ (u i * v j * (w.map x).prod) := fun w => rfl
    rw [hleft] at h
    -- h now has scalar multiplication in ℂ; normalize to multiplication
    simpa only [smul_eq_mul, mul_assoc, hright] using h
  -- rewrite all inner sums with hstep and collect the factorial outside
  have hrewrite :
      ∑ i, ∑ j, ∑ P ∈ bulkMonomials I n,
        ε (odd i) (odd j) (P.toMultiset.toList.countP odd) *
          (ψ (u i * v j * superMonomial x P) *
            (descendantBulkCoefficient odd P (fun w => K (b i :: b j :: w.map b)) : ℂ)) =
      ((n.factorial : ℂ)⁻¹) *
        ∑ i, ∑ j, ∑ P ∈ bulkMonomials I n,
          ∑ w ∈ P.toMultiset.toList.permutations.toFinset,
            (ε (odd i) (odd j) (w.countP odd) *
              ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2) *
                ψ (u i * v j * (w.map x).prod))) *
              K (b i :: b j :: w.map b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [hstep i j P]
    rw [(mem_bulkMonomials n P).mp hP]
    -- now compare the scalar multiples and the identifications of the parity counts
    let xw : List I → ℂ := fun w =>
      ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2) *
        ψ (u i * v j * (w.map x).prod)) *
        K (b i :: b j :: w.map b)
    have hsum : (∑ w ∈ P.toMultiset.toList.permutations.toFinset, xw w) =
        ∑ w ∈ P.toMultiset.toList.permutations.toFinset, xw w := rfl
    change ε (odd i) (odd j) (P.toMultiset.toList.countP odd) *
        ((n.factorial : ℂ)⁻¹ *
          ∑ w ∈ P.toMultiset.toList.permutations.toFinset, xw w) =
      (n.factorial : ℂ)⁻¹ *
        ∑ w ∈ P.toMultiset.toList.permutations.toFinset,
          (ε (odd i) (odd j) (w.countP odd) *
            ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2) *
              ψ (u i * v j * (w.map x).prod))) *
            K (b i :: b j :: w.map b)
    have hright :
        (∑ w ∈ P.toMultiset.toList.permutations.toFinset,
          (ε (odd i) (odd j) (w.countP odd) *
            ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2) *
              ψ (u i * v j * (w.map x).prod))) *
            K (b i :: b j :: w.map b)) =
        ε (odd i) (odd j) (P.toMultiset.toList.countP odd) *
          ∑ w ∈ P.toMultiset.toList.permutations.toFinset, xw w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwperm : w.Perm P.toMultiset.toList :=
        List.mem_permutations.mp (List.mem_toFinset.mp hw)
      have hcount := hwperm.countP_eq odd
      simp only [xw]
      rw [hcount]
      ring_nf
    rw [hright]
    ring_nf
  rw [hrewrite]
  -- reindex P and its permutations by all index words
  have hword : ∀ i j : I,
      ∑ P ∈ bulkMonomials I n,
        ∑ w ∈ P.toMultiset.toList.permutations.toFinset,
          (ε (odd i) (odd j) (w.countP odd) *
            ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2) *
              ψ (u i * v j * (w.map x).prod))) *
            K (b i :: b j :: w.map b) =
      ∑ f : Fin n → I,
        (ε (odd i) (odd j) ((List.ofFn f).countP odd) *
          ((-1 : ℂ) ^ (((List.ofFn f).countP odd) * (((List.ofFn f).countP odd) - 1) / 2) *
            ψ (u i * v j * ((List.ofFn f).map x).prod))) *
          K (b i :: b j :: (List.ofFn f).map b) := by
    intro i j
    rw [sum_bulkMonomials_words n (fun w : List I =>
      (ε (odd i) (odd j) (w.countP odd) *
        ((-1 : ℂ) ^ (w.countP odd * (w.countP odd - 1) / 2) *
          ψ (u i * v j * (w.map x).prod))) *
        K (b i :: b j :: w.map b))]
  simp_rw [hword]
  -- split the sum over f and i,j into sum over g = Fin.cons i (Fin.cons j f)
  let e1 : I × (Fin (n + 1) → I) ≃ (Fin (n + 2) → I) :=
    Fin.consEquiv (fun _ : Fin (n + 2) => I)
  let e2 : I × (Fin n → I) ≃ (Fin (n + 1) → I) :=
    Fin.consEquiv (fun _ : Fin (n + 1) => I)
  let e : I × (I × (Fin n → I)) ≃ (Fin (n + 2) → I) :=
    ((Equiv.refl I).prodCongr e2).trans e1
  have he_apply : ∀ (i j : I) (f : Fin n → I),
      e (i, (j, f)) = Fin.cons i (Fin.cons j f) := by
    intro i j f
    simp [e, e1, e2, Fin.consEquiv_apply]
  -- turn nested i,j,f sums into a sum over the product type, then over g
  have hsplit :
      ∑ i, ∑ j, ∑ f : Fin n → I,
        (ε (odd i) (odd j) ((List.ofFn f).countP odd) *
          ((-1 : ℂ) ^ (((List.ofFn f).countP odd) * (((List.ofFn f).countP odd) - 1) / 2) *
            ψ (u i * v j * ((List.ofFn f).map x).prod))) *
          K (b i :: b j :: (List.ofFn f).map b) =
      ∑ g : Fin (n + 2) → I,
        (ε (odd (g 0)) (odd (g (Fin.succ 0)))
            ((List.ofFn fun r : Fin n => odd (g (Fin.succ (Fin.succ r)))).countP id) *
          (-1 : ℂ) ^
            (((List.ofFn fun r : Fin n => odd (g (Fin.succ (Fin.succ r)))).countP id) *
              (((List.ofFn fun r : Fin n => odd (g (Fin.succ (Fin.succ r)))).countP id) - 1) / 2) *
          ψ ((List.ofFn fun r : Fin (n + 2) =>
            (Fin.cons u (Fin.cons v (fun _ : Fin n => x)) : Fin (n + 2) → I → R) r (g r)).prod)) *
          K (List.ofFn fun r : Fin (n + 2) => b (g r)) := by
    let G : I → I → (Fin n → I) → ℂ := fun i j f =>
      (ε (odd i) (odd j) ((List.ofFn f).countP odd) *
        ((-1 : ℂ) ^ (((List.ofFn f).countP odd) * (((List.ofFn f).countP odd) - 1) / 2) *
          ψ (u i * v j * ((List.ofFn f).map x).prod))) *
        K (b i :: b j :: (List.ofFn f).map b)
    have hprod : (∑ i, ∑ j, ∑ f : Fin n → I, G i j f) =
        ∑ p : I × (I × (Fin n → I)), G p.1 p.2.1 p.2.2 := by
      calc (∑ i, ∑ j, ∑ f : Fin n → I, G i j f)
          = ∑ i, ∑ q : I × (Fin n → I), G i q.1 q.2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact (Fintype.sum_prod_type' (fun (j : I) (f : Fin n → I) => G i j f)).symm
        _ = ∑ p : I × (I × (Fin n → I)), G p.1 p.2.1 p.2.2 := by
              exact (Fintype.sum_prod_type'
                (fun (i : I) (q : I × (Fin n → I)) => G i q.1 q.2)).symm
    rw [hprod]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨i, j, f⟩
    rw [he_apply i j f]
    have h0 : (Fin.cons i (Fin.cons j f) : Fin (n + 2) → I) 0 = i := rfl
    have h1 : (Fin.cons i (Fin.cons j f) : Fin (n + 2) → I) (Fin.succ 0) = j := rfl
    have hrest : ∀ r : Fin n,
        (Fin.cons i (Fin.cons j f) : Fin (n + 2) → I) (Fin.succ (Fin.succ r)) = f r :=
      fun r => rfl
    rw [h0, h1]
    have hbits : (fun r : Fin n => odd ((Fin.cons i (Fin.cons j f) : Fin (n + 2) → I)
        (Fin.succ (Fin.succ r)))) = fun r => odd (f r) := by
      funext r; rw [hrest r]
    have hcount : (List.ofFn fun r : Fin n => odd ((Fin.cons i (Fin.cons j f) :
        Fin (n + 2) → I) (Fin.succ (Fin.succ r)))).countP id =
        (List.ofFn f).countP odd := by
      rw [hbits]
      have := congrArg (List.countP id) (List.map_ofFn (f := f) (g := odd))
      rw [List.countP_map] at this
      exact this.symm
    rw [hcount]
    have hprod' : (List.ofFn fun r : Fin (n + 2) =>
          (Fin.cons u (Fin.cons v (fun _ : Fin n => x)) : Fin (n + 2) → I → R) r
            ((Fin.cons i (Fin.cons j f) : Fin (n + 2) → I) r)).prod =
        u i * v j * ((List.ofFn f).map x).prod := by
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, List.map_ofFn, Function.comp_def]
      rw [mul_assoc]
    rw [hprod']
    have hlist : (List.ofFn fun r : Fin (n + 2) =>
          b ((Fin.cons i (Fin.cons j f) : Fin (n + 2) → I) r)) =
        b i :: b j :: (List.ofFn f).map b := by
      rw [List.ofFn_succ, List.ofFn_succ, List.map_ofFn]
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_def]
    rw [hlist]
    simp only [G]
    ring
  rw [hsplit]
  -- replace K by M using the multilinear witness
  have hKM : ∀ g : Fin (n + 2) → I,
      K (List.ofFn fun r : Fin (n + 2) => b (g r)) = M (fun r => b (g r)) := by
    intro g
    exact (hM (fun r => b (g r))).symm
  simp_rw [hKM]
  rfl

/-- The scalar sum with two distinguished insertions and normalized background words does not
depend on the homogeneous basis. -/
theorem twoInsertion_scalar_change
    {I I' R H : Type*} [Fintype I] [LinearOrder I] [Fintype I'] [LinearOrder I']
    [Ring R] [Algebra ℂ R] [AddCommGroup H] [Module ℂ H]
    (ϑ : I → ℤ) (ϑ' : I' → ℤ)
    (x u v : I → R) (x' u' v' : I' → R)
    (odd : I → Bool) (odd' : I' → Bool)
    (hodd : ∀ i, odd i = true ↔ Odd (ϑ i))
    (hodd' : ∀ i, odd' i = true ↔ Odd (ϑ' i))
    (hx : ∀ i j, x i * x j = superSwapSign ϑ i j • (x j * x i))
    (hx' : ∀ i j, x' i * x' j = superSwapSign ϑ' i j • (x' j * x' i))
    (C : I → I' → ℂ)
    (hyx : ∀ q, x' q = ∑ i, C i q • x i)
    (hyu : ∀ q, u' q = ∑ i, C i q • u i)
    (hyv : ∀ q, v' q = ∑ i, C i q • v i)
    (b : I → H) (b' : I' → H)
    (hb : ∀ i, b i = ∑ q, C i q • b' q)
    (hC : ∀ i q, C i q ≠ 0 → odd i = odd' q)
    (ψ : R →ₗ[ℂ] ℂ) (n : ℕ) (K : List H → ℂ)
    (hK : ∃ M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 2) => H) ℂ,
      ∀ w : Fin (n + 2) → H, M w = K (List.ofFn w))
    (ε : Bool → Bool → ℕ → ℂ) :
    ∑ i, ∑ j, ∑ P ∈ bulkMonomials I n,
      ε (odd i) (odd j) (P.toMultiset.toList.countP odd) *
        (ψ (u i * v j * superMonomial x P) *
          (descendantBulkCoefficient odd P (fun w => K (b i :: b j :: w.map b)) : ℂ)) =
    ∑ i, ∑ j, ∑ P ∈ bulkMonomials I' n,
      ε (odd' i) (odd' j) (P.toMultiset.toList.countP odd') *
        (ψ (u' i * v' j * superMonomial x' P) *
          (descendantBulkCoefficient odd' P (fun w => K (b' i :: b' j :: w.map b')) : ℂ)) := by
  rw [twoInsertion_symmetrization ϑ x u v odd hodd hx ψ b n K hK ε,
    twoInsertion_symmetrization ϑ' x' u' v' odd' hodd' hx' ψ b' n K hK ε]
  congr 1
  let y : Fin (n + 2) → I → R := Fin.cons u (Fin.cons v (fun _ : Fin n => x))
  let y' : Fin (n + 2) → I' → R := Fin.cons u' (Fin.cons v' (fun _ : Fin n => x'))
  let εw : (Fin (n + 2) → Bool) → ℂ := fun β =>
    ε (β 0) (β (Fin.succ 0))
        ((List.ofFn fun r : Fin n => β (Fin.succ (Fin.succ r))).countP id) *
      (-1 : ℂ) ^
        (((List.ofFn fun r : Fin n => β (Fin.succ (Fin.succ r))).countP id) *
          (((List.ofFn fun r : Fin n => β (Fin.succ (Fin.succ r))).countP id) - 1) / 2)
  have hy : ∀ r q, y' r q = ∑ i, C i q • y r i := by
    intro r q
    refine Fin.cases ?_ (fun r' => ?_) r
    · exact hyu q
    · refine Fin.cases ?_ (fun r'' => ?_) r'
      · exact hyv q
      · exact hyx q
  have hmain := multilinearWordSum_change (N := n + 2) y y' C hy b b' hb odd odd' hC εw ψ
    (hK.choose)
  -- adjust the associativity of the scalar products in the two sides
  have hleft :
      (∑ g : Fin (n + 2) → I,
        (ε (odd (g 0)) (odd (g (Fin.succ 0)))
            ((List.ofFn fun r : Fin n => odd (g (Fin.succ (Fin.succ r)))).countP id) *
          (-1 : ℂ) ^
            (((List.ofFn fun r : Fin n => odd (g (Fin.succ (Fin.succ r)))).countP id) *
              (((List.ofFn fun r : Fin n => odd (g (Fin.succ (Fin.succ r)))).countP id) - 1) / 2) *
          ψ ((List.ofFn fun r : Fin (n + 2) =>
            (Fin.cons u (Fin.cons v (fun _ : Fin n => x)) : Fin (n + 2) → I → R) r (g r)).prod)) •
        (hK.choose) (fun r => b (g r))) =
      ∑ g : Fin (n + 2) → I,
        (εw (fun r => odd (g r)) * ψ (List.ofFn fun r => y r (g r)).prod) •
        (hK.choose) (fun r => b (g r)) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
  have hright :
      (∑ g : Fin (n + 2) → I',
        (ε (odd' (g 0)) (odd' (g (Fin.succ 0)))
            ((List.ofFn fun r : Fin n => odd' (g (Fin.succ (Fin.succ r)))).countP id) *
          (-1 : ℂ) ^
            (((List.ofFn fun r : Fin n => odd' (g (Fin.succ (Fin.succ r)))).countP id) *
              (((List.ofFn fun r : Fin n => odd' (g (Fin.succ (Fin.succ r)))).countP id) - 1) / 2) *
          ψ ((List.ofFn fun r : Fin (n + 2) =>
            (Fin.cons u' (Fin.cons v' (fun _ : Fin n => x')) : Fin (n + 2) → I' → R) r (g r)).prod)) •
        (hK.choose) (fun r => b' (g r))) =
      ∑ g : Fin (n + 2) → I',
        (εw (fun r => odd' (g r)) * ψ (List.ofFn fun r => y' r (g r)).prod) •
        (hK.choose) (fun r => b' (g r)) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
  rw [hleft, hright, hmain]

end HodgeAtoms
