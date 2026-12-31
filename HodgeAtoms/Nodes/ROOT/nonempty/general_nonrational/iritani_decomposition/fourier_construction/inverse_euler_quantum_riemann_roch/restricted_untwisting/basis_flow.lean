module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.dual_matrices
import Mathlib.Data.Fin.Tuple.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.flow_reindexing
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

variable {H : Type*} [Ring H] [Algebra ℂ H] {I : Type*} [Fintype I] (φ : Module.Basis I ℂ H)
  {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Expansion of one argument of a multilinear form in a basis. -/
theorem multilinear_expand_update {n : ℕ}
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => H) R) (a : Fin n → H) (r : Fin n) (x : H) :
    f (Function.update a r x) =
      ∑ μ, algebraMap ℂ R (φ.repr x μ) * f (Function.update a r (φ μ)) := by
  conv_lhs => rw [← φ.sum_repr x]
  rw [MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MultilinearMap.map_update_smul, Algebra.smul_def]
  rfl

theorem multilinear_expand_cons {n : ℕ}
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) => H) R) (a : Fin n → H) (x : H) :
    f (Fin.cons (α := fun _ => H) x a) =
      ∑ μ, algebraMap ℂ R (φ.repr x μ) * f (Fin.cons (α := fun _ => H) (φ μ) a) := by
  have h : ∀ y, (Fin.cons (α := fun _ => H) y a : Fin (n + 1) → H) =
      Function.update (Fin.cons (α := fun _ => H) 0 a) 0 y := fun y => by
    rw [Fin.update_cons_zero]
  rw [h x, multilinear_expand_update φ]
  exact Finset.sum_congr rfl fun μ _ => by rw [h (φ μ)]

theorem multilinear_expand_snoc {n : ℕ}
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) => H) R) (a : Fin n → H) (x : H) :
    f (Fin.snoc (α := fun _ => H) a x) =
      ∑ μ, algebraMap ℂ R (φ.repr x μ) * f (Fin.snoc (α := fun _ => H) a (φ μ)) := by
  have h : ∀ y, (Fin.snoc (α := fun _ => H) a y : Fin (n + 1) → H) =
      Function.update (Fin.snoc (α := fun _ => H) a 0) (Fin.last n) y := fun y => by
    rw [Fin.update_snoc_last]
  rw [h x, multilinear_expand_update φ]
  exact Finset.sum_congr rfl fun μ _ => by rw [h (φ μ)]

/-- The flow of multilinear correlators, evaluated on basis words. -/
theorem basis_flow {Γ ι κ : Type*} (φd : I → H)
    (C : ∀ n : ℕ, Γ → (Fin n → ℕ) → MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => H) R)
    (c : ∀ n, Γ → (Fin n → I) → (Fin n → ℕ) → R)
    (hc : ∀ n d w k, c n d w k = C n d k fun i => φ (w i))
    (D : R → R) (N : ℕ) (zs : Finset ι) (ch : ι → H) (coef : ℕ → ι → R)
    (ys : Finset κ) (cy : κ → R) (v : κ → H)
    (P : ℕ → I → I → R)
    (hP : ∀ j a b, P j a b = ∑ z ∈ zs, coef j z * algebraMap ℂ R (φ.repr (ch z * φ b) a))
    (pe : ℕ → I → R)
    (hpe : ∀ j a, pe j a = ∑ z ∈ zs, coef j z * algebraMap ℂ R (φ.repr (ch z) a))
    (γ : I → I → R)
    (hγ : ∀ b e, γ b e = ∑ y ∈ ys, cy y * algebraMap ℂ R (φ.repr (v y * φd e) b))
    (sp : Γ → Finset (Γ × Γ)) (deg : I → ℕ) {n : ℕ} (d : Γ) (w : Fin n → I) (k : Fin n → ℕ)
    (q : ℕ) (o : I) (sg : Finset (Fin n) → R)
    (hflow : D (C (n + 1) d (Fin.snoc (α := fun _ => ℕ) k q)
          (Fin.snoc (α := fun _ => H) (fun i => φ (w i)) (φ o))) =
      ∑ j ∈ Finset.range N, ∑ z ∈ zs, coef j z *
        (C (n + 2) d (Fin.cons (α := fun _ => ℕ) j (Fin.snoc (α := fun _ => ℕ) k q))
            (Fin.cons (α := fun _ => H) (ch z)
              (Fin.snoc (α := fun _ => H) (fun i => φ (w i)) (φ o))) -
          (∑ r : Fin n, if 1 ≤ k r + j then
            C (n + 1) d (Fin.snoc (α := fun _ => ℕ) (Function.update k r (k r + j - 1)) q)
              (Fin.snoc (α := fun _ => H) (Function.update (fun i => φ (w i)) r
                (ch z * φ (w r))) (φ o)) else 0) -
          (if 1 ≤ q + j then
            C (n + 1) d (Fin.snoc (α := fun _ => ℕ) k (q + j - 1))
              (Fin.snoc (α := fun _ => H) (fun i => φ (w i)) (ch z * φ o)) else 0) +
          ∑ dd ∈ sp d, ∑ m ∈ Finset.range (j - 1), (-1) ^ m * ∑ S : Finset (Fin n), sg S *
            ∑ e : I, (-1) ^ deg e *
              (C (S.card + 1) dd.1
                (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m)
                (Fin.snoc (α := fun _ => H) (fun i => φ (w (S.orderEmbOfFin rfl i))) (φ e)) *
              ∑ y ∈ ys, cy y *
                C (Sᶜ.card + 2) dd.2
                  (Fin.cons (α := fun _ => ℕ) (j - 2 - m) (Fin.snoc (α := fun _ => ℕ)
                    (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q))
                  (Fin.cons (α := fun _ => H) (ch z * (v y * φd e))
                    (Fin.snoc (α := fun _ => H)
                      (fun i => φ (w (Sᶜ.orderEmbOfFin rfl i))) (φ o)))))) :
    D (c (n + 1) d (Fin.snoc (α := fun _ => I) w o) (Fin.snoc (α := fun _ => ℕ) k q)) =
      ∑ j ∈ Finset.range N,
        (∑ μ, pe j μ * c (n + 2) d (Fin.cons (α := fun _ => I) μ (Fin.snoc (α := fun _ => I) w o))
            (Fin.cons (α := fun _ => ℕ) j (Fin.snoc (α := fun _ => ℕ) k q)) -
          (∑ r, if 1 ≤ k r + j then ∑ μ, P j μ (w r) *
            c (n + 1) d (Fin.snoc (α := fun _ => I) (Function.update w r μ) o)
              (Fin.snoc (α := fun _ => ℕ) (Function.update k r (k r + j - 1)) q) else 0) -
          (if 1 ≤ q + j then ∑ μ, P j μ o * c (n + 1) d (Fin.snoc (α := fun _ => I) w μ)
            (Fin.snoc (α := fun _ => ℕ) k (q + j - 1)) else 0) +
          ∑ dd ∈ sp d, ∑ m ∈ Finset.range (j - 1), (-1) ^ m * ∑ S : Finset (Fin n), sg S *
            ∑ e, (-1) ^ deg e * (c (S.card + 1) dd.1
              (Fin.snoc (α := fun _ => I) (fun i => w (S.orderEmbOfFin rfl i)) e)
              (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m) *
              ∑ μ, (∑ b', P j μ b' * γ b' e) * c (Sᶜ.card + 2) dd.2
                (Fin.cons (α := fun _ => I) μ
                  (Fin.snoc (α := fun _ => I) (fun i => w (Sᶜ.orderEmbOfFin rfl i)) o))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m)
                  (Fin.snoc (α := fun _ => ℕ) (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q)))) := by
  have hsn : ∀ {m : ℕ} (u : Fin m → I) (x : I),
      (fun i => φ ((Fin.snoc (α := fun _ => I) u x : Fin (m + 1) → I) i)) =
        Fin.snoc (α := fun _ => H) (fun i => φ (u i)) (φ x) := fun u x =>
    Fin.comp_snoc (fun a => φ a) u x
  have hcn : ∀ {m : ℕ} (u : Fin m → I) (x : I),
      (fun i => φ ((Fin.cons (α := fun _ => I) x u : Fin (m + 1) → I) i)) =
        Fin.cons (α := fun _ => H) (φ x) (fun i => φ (u i)) := fun u x =>
    Fin.comp_cons (fun a => φ a) x u
  have hup : ∀ (r : Fin n) (x : I), (fun i => φ (Function.update w r x i)) =
      Function.update (fun i => φ (w i)) r (φ x) := fun r x =>
    Function.comp_update (fun a => φ a) w r x
  have hsu : ∀ (r : Fin n) (x y : H),
      (Fin.snoc (α := fun _ => H) (Function.update (fun i => φ (w i)) r x) y : Fin (n + 1) → H) =
        Function.update (Fin.snoc (α := fun _ => H) (fun i => φ (w i)) y) r.castSucc x :=
    fun r x y => Fin.snoc_update (α := fun _ => H) _ _ _ _
  have hzμ : ∀ (a : ι → I → ℂ) (cf : ι → R) (g : I → R),
      ∑ z ∈ zs, cf z * ∑ μ, algebraMap ℂ R (a z μ) * g μ =
        ∑ μ, (∑ z ∈ zs, cf z * algebraMap ℂ R (a z μ)) * g μ := by
    intro a cf g
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun z _ => by ring
  -- the matrix of the class at the node
  have hnode : ∀ j e (g : I → R), ∑ z ∈ zs, coef j z * ∑ y ∈ ys, cy y *
      ∑ μ, algebraMap ℂ R (φ.repr (ch z * (v y * φd e)) μ) * g μ =
        ∑ μ, (∑ b', P j μ b' * γ b' e) * g μ := by
    intro j e g
    have h1 : ∀ z, ∑ y ∈ ys, cy y *
        ∑ μ, algebraMap ℂ R (φ.repr (ch z * (v y * φd e)) μ) * g μ =
        ∑ μ, (∑ b', algebraMap ℂ R (φ.repr (ch z * φ b') μ) * γ b' e) * g μ := by
      intro z
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      simp only [hγ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [repr_mul_expand, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [map_mul]
      ring
    rw [Finset.sum_congr rfl fun z _ => congrArg (fun t => coef j z * t) (h1 z)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [hP, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun z _ => by ring
  simp only [hc, hsn, hcn, hup]
  rw [hflow]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · congr 1
      · rw [Finset.sum_congr rfl fun z _ => congrArg _ (multilinear_expand_cons φ _ _ (ch z)), hzμ]
        exact Finset.sum_congr rfl fun μ _ => by rw [hpe]
      · rw [sum_mul_sum_exchange]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with h
        · simp only [hsu]
          rw [Finset.sum_congr rfl fun z _ => congrArg _
            (multilinear_expand_update φ _ _ _ (ch z * φ (w r))), hzμ]
          exact Finset.sum_congr rfl fun μ _ => by rw [hP]
        · simp
    · split_ifs with h
      · rw [Finset.sum_congr rfl fun z _ => congrArg _
          (multilinear_expand_snoc φ _ _ (ch z * φ o)), hzμ]
        exact Finset.sum_congr rfl fun μ _ => by rw [hP]
      · simp
  · conv_lhs => arg 2; ext x; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun dd _ => ?_
    rw [sum_mul_sum_exchange]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sum_mul_const_exchange]
    refine congrArg _ ?_
    conv_lhs => arg 2; ext e; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [sum_mul_const_exchange]
    refine congrArg _ ?_
    conv_lhs => arg 2; ext e; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sum_mul_const_exchange]
    refine congrArg _ ?_
    rw [sum_mul_const_exchange]
    refine congrArg _ ?_
    rw [← hnode j e]
    refine Finset.sum_congr rfl fun z _ => congrArg _ ?_
    exact Finset.sum_congr rfl fun y _ => congrArg _ (multilinear_expand_cons φ _ _ _)

end HodgeAtoms.QRR
