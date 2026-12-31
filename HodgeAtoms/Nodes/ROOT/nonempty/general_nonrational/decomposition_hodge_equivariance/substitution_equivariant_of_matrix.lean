module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IsSubstitutionEquivariant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Defs

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- A linear change of basis in both variables of a tensor product preserves equivariance of an
R-linear decomposition isomorphism, provided the matrix entries of the isomorphism transform by
the given matrices `M`, `MX`, `MZ` and the substitution is an `R`-algebra homomorphism. -/
theorem isSubstitutionEquivariant_of_matrix
    {R T : Type*} [CommRing R] [Ring T] [Algebra R T]
    {V VX VZ : Type*} [AddCommGroup V] [Module R V] [AddCommGroup VX] [Module R VX]
    [AddCommGroup VZ] [Module R VZ]
    {J JX JZ : Type*} [Fintype J] [DecidableEq J] [Fintype JX] [DecidableEq JX]
    [Fintype JZ] [DecidableEq JZ] {m : ℕ}
    (c : Module.Basis J R V) (cX : Module.Basis JX R VX) (cZ : Module.Basis JZ R VZ)
    (σ : T →ₐ[R] T) (M : Matrix J J R) (MX : Matrix JX JX R) (MZ : Matrix JZ JZ R)
    (τc : JX → T) (ςc : Fin m → JZ → T)
    (Ψ : V ⊗[R] T ≃ₗ[R] (VX ⊗[R] T) × (Fin m → VZ ⊗[R] T))
    (hleft : ∀ (f : T) (y : V ⊗[R] T),
      Ψ (LinearMap.lTensor V (LinearMap.mulLeft R f) y) =
        (LinearMap.lTensor VX (LinearMap.mulLeft R f) (Ψ y).1,
          fun j => LinearMap.lTensor VZ (LinearMap.mulLeft R f) ((Ψ y).2 j)))
    (hτ : ∀ i, σ (τc i) = ∑ k, MX i k • τc k)
    (hς : ∀ j l, σ (ςc j l) = ∑ k, MZ l k • ςc j k)
    (PX : JX → J → T) (PZ : Fin m → JZ → J → T)
    (hΨX : ∀ a, (Ψ (c a ⊗ₜ[R] 1)).1 = ∑ i, cX i ⊗ₜ[R] PX i a)
    (hΨZ : ∀ a j, (Ψ (c a ⊗ₜ[R] 1)).2 j = ∑ l, cZ l ⊗ₜ[R] PZ j l a)
    (hPX : ∀ i a, ∑ b, M b a • σ (PX i b) = ∑ k, MX i k • PX k a)
    (hPZ : ∀ j l a, ∑ b, M b a • σ (PZ j l b) = ∑ k, MZ l k • PZ j k a) :
    IsSubstitutionEquivariant c cX cZ σ M MX MZ τc ςc Ψ := by
  classical
  -- `Ψ` on left-scalar multiples of the basis vectors of `V`.
  have hPsiLeft : ∀ (a : J) (f : T),
      (Ψ (LinearMap.lTensor V (LinearMap.mulLeft R f) (c a ⊗ₜ[R] (1 : T)))).1 =
        ∑ i, cX i ⊗ₜ[R] (f * PX i a) ∧
      (∀ j : Fin m,
        (Ψ (LinearMap.lTensor V (LinearMap.mulLeft R f) (c a ⊗ₜ[R] (1 : T)))).2 j =
          ∑ l, cZ l ⊗ₜ[R] (f * PZ j l a)) := by
    intro a f
    have h := hleft f (c a ⊗ₜ[R] (1 : T))
    constructor
    · rw [h, hΨX a, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
    · intro j
      rw [h]
      simp only
      rw [hΨZ a j, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
  let P : (V ⊗[R] T) → Prop := fun y =>
    LinearMap.lTensor VX σ.toLinearMap
        (Ψ (LinearMap.rTensor T (Matrix.toLin c c M) y)).1 =
      LinearMap.rTensor T (Matrix.toLin cX cX MX)
        (Ψ (LinearMap.lTensor V σ.toLinearMap y)).1 ∧
    ∀ j : Fin m,
      LinearMap.lTensor VZ σ.toLinearMap
          ((Ψ (LinearMap.rTensor T (Matrix.toLin c c M) y)).2 j) =
        LinearMap.rTensor T (Matrix.toLin cZ cZ MZ)
          ((Ψ (LinearMap.lTensor V σ.toLinearMap y)).2 j)
  have hP0 : P 0 := by
    constructor
    · simp only [map_zero, Prod.fst_zero]
    · intro j
      simp only [map_zero, Prod.snd_zero, Pi.zero_apply]
  have hPadd : ∀ y z : V ⊗[R] T, P y → P z → P (y + z) := by
    intro y z hy hz
    rcases hy with ⟨hy1, hy2⟩
    rcases hz with ⟨hz1, hz2⟩
    constructor
    · simp only [map_add, Prod.fst_add]
      rw [hy1, hz1]
    · intro j
      simp only [map_add, Prod.snd_add, Pi.add_apply]
      rw [hy2 j, hz2 j]
  have hPsmul : ∀ (r : R) (y : V ⊗[R] T), P y → P (r • y) := by
    intro r y hy
    rcases hy with ⟨hy1, hy2⟩
    constructor
    · simp only [map_smul, Prod.smul_fst]
      rw [hy1]
    · intro j
      simp only [map_smul, Prod.smul_snd, Pi.smul_apply]
      rw [hy2 j]
  have hPure : ∀ (a : J) (t : T), P (c a ⊗ₜ[R] t) := by
    intro a t
    have hrt : LinearMap.rTensor T (Matrix.toLin c c M) (c a ⊗ₜ[R] t) =
        ∑ j, LinearMap.lTensor V
          (LinearMap.mulLeft R (algebraMap R T (M j a) * t)) (c j ⊗ₜ[R] (1 : T)) := by
      rw [LinearMap.rTensor_tmul, Matrix.toLin_self, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mul_one]
      rw [TensorProduct.smul_tmul]
      congr 1
      exact Algebra.smul_def (M j a) t
    have hrx : Ψ (LinearMap.rTensor T (Matrix.toLin c c M) (c a ⊗ₜ[R] t)) =
        ∑ j, Ψ (LinearMap.lTensor V
          (LinearMap.mulLeft R (algebraMap R T (M j a) * t)) (c j ⊗ₜ[R] (1 : T))) := by
      rw [hrt, map_sum]
    have hL1a : (Ψ (LinearMap.rTensor T (Matrix.toLin c c M) (c a ⊗ₜ[R] t))).1 =
        ∑ j, ∑ i, cX i ⊗ₜ[R] ((algebraMap R T (M j a) * t) * PX i j) := by
      rw [hrx, Prod.fst_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (hPsiLeft j (algebraMap R T (M j a) * t)).1
    have hL1 : LinearMap.lTensor VX σ.toLinearMap
        (Ψ (LinearMap.rTensor T (Matrix.toLin c c M) (c a ⊗ₜ[R] t))).1 =
        ∑ i, cX i ⊗ₜ[R] (σ t * ∑ k, algebraMap R T (MX i k) * PX k a) := by
      rw [hL1a]
      simp only [map_sum, LinearMap.lTensor_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.tmul_sum]
      congr 1
      calc
        ∑ j, σ ((algebraMap R T (M j a) * t) * PX i j)
            = ∑ j, σ t * (algebraMap R T (M j a) * σ (PX i j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul, map_mul, AlgHom.commutes σ (M j a),
                Algebra.commutes (M j a) (σ t), mul_assoc]
        _ = σ t * ∑ j, algebraMap R T (M j a) * σ (PX i j) := by
              rw [Finset.mul_sum]
        _ = σ t * ∑ k, algebraMap R T (MX i k) * PX k a := by
              congr 1
              calc
                ∑ j, algebraMap R T (M j a) * σ (PX i j)
                    = ∑ j, M j a • σ (PX i j) := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      rw [Algebra.smul_def]
                _ = ∑ k, MX i k • PX k a := hPX i a
                _ = ∑ k, algebraMap R T (MX i k) * PX k a := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [Algebra.smul_def]
    have hy2x : (Ψ (LinearMap.lTensor V σ.toLinearMap (c a ⊗ₜ[R] t))).1 =
        ∑ k, cX k ⊗ₜ[R] (σ t * PX k a) := by
      have hl : LinearMap.lTensor V σ.toLinearMap (c a ⊗ₜ[R] t) =
          LinearMap.lTensor V (LinearMap.mulLeft R (σ t)) (c a ⊗ₜ[R] (1 : T)) := by
        calc LinearMap.lTensor V σ.toLinearMap (c a ⊗ₜ[R] t)
            = c a ⊗ₜ[R] (σ t) := LinearMap.lTensor_tmul ..
          _ = LinearMap.lTensor V (LinearMap.mulLeft R (σ t)) (c a ⊗ₜ[R] (1 : T)) := by
                rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mul_one]
      rw [hl]
      exact (hPsiLeft a (σ t)).1
    have hR1 : LinearMap.rTensor T (Matrix.toLin cX cX MX)
        (Ψ (LinearMap.lTensor V σ.toLinearMap (c a ⊗ₜ[R] t))).1 =
        ∑ i, cX i ⊗ₜ[R] (σ t * ∑ k, algebraMap R T (MX i k) * PX k a) := by
      rw [hy2x, map_sum]
      calc
        ∑ k, LinearMap.rTensor T (Matrix.toLin cX cX MX) (cX k ⊗ₜ[R] (σ t * PX k a))
            = ∑ k, ∑ i, cX i ⊗ₜ[R]
                (algebraMap R T (MX i k) * (σ t * PX k a)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [LinearMap.rTensor_tmul, Matrix.toLin_self, TensorProduct.sum_tmul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [TensorProduct.smul_tmul]
              congr 1
              exact Algebra.smul_def (MX i k) (σ t * PX k a)
        _ = ∑ i, cX i ⊗ₜ[R] (σ t * ∑ k, algebraMap R T (MX i k) * PX k a) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← TensorProduct.tmul_sum]
              congr 1
              calc
                ∑ k, algebraMap R T (MX i k) * (σ t * PX k a)
                    = ∑ k, σ t * (algebraMap R T (MX i k) * PX k a) := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [← mul_assoc, Algebra.commutes (MX i k) (σ t), mul_assoc]
                _ = σ t * ∑ k, algebraMap R T (MX i k) * PX k a := by
                      rw [Finset.mul_sum]
    have hLZ : ∀ q : Fin m,
        (Ψ (LinearMap.rTensor T (Matrix.toLin c c M) (c a ⊗ₜ[R] t))).2 q =
          ∑ b, ∑ i, cZ i ⊗ₜ[R] ((algebraMap R T (M b a) * t) * PZ q i b) := by
      intro q
      rw [hrx]
      simp only [Prod.snd_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact (hPsiLeft b (algebraMap R T (M b a) * t)).2 q
    have hLZ' : ∀ q : Fin m,
        LinearMap.lTensor VZ σ.toLinearMap
            ((Ψ (LinearMap.rTensor T (Matrix.toLin c c M) (c a ⊗ₜ[R] t))).2 q) =
          ∑ i, cZ i ⊗ₜ[R] (σ t * ∑ k, algebraMap R T (MZ i k) * PZ q k a) := by
      intro q
      rw [hLZ q]
      simp only [map_sum, LinearMap.lTensor_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.tmul_sum]
      congr 1
      calc
        ∑ b, σ ((algebraMap R T (M b a) * t) * PZ q i b)
            = ∑ b, σ t * (algebraMap R T (M b a) * σ (PZ q i b)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [map_mul, map_mul, AlgHom.commutes σ (M b a),
                Algebra.commutes (M b a) (σ t), mul_assoc]
        _ = σ t * ∑ b, algebraMap R T (M b a) * σ (PZ q i b) := by
              rw [Finset.mul_sum]
        _ = σ t * ∑ k, algebraMap R T (MZ i k) * PZ q k a := by
              congr 1
              calc
                ∑ b, algebraMap R T (M b a) * σ (PZ q i b)
                    = ∑ b, M b a • σ (PZ q i b) := by
                      refine Finset.sum_congr rfl fun b _ => ?_
                      rw [Algebra.smul_def]
                _ = ∑ k, MZ i k • PZ q k a := hPZ q i a
                _ = ∑ k, algebraMap R T (MZ i k) * PZ q k a := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [Algebra.smul_def]
    have hy2z : ∀ q : Fin m,
        (Ψ (LinearMap.lTensor V σ.toLinearMap (c a ⊗ₜ[R] t))).2 q =
          ∑ i, cZ i ⊗ₜ[R] (σ t * PZ q i a) := by
      intro q
      have hl : LinearMap.lTensor V σ.toLinearMap (c a ⊗ₜ[R] t) =
          LinearMap.lTensor V (LinearMap.mulLeft R (σ t)) (c a ⊗ₜ[R] (1 : T)) := by
        calc LinearMap.lTensor V σ.toLinearMap (c a ⊗ₜ[R] t)
            = c a ⊗ₜ[R] (σ t) := LinearMap.lTensor_tmul ..
          _ = LinearMap.lTensor V (LinearMap.mulLeft R (σ t)) (c a ⊗ₜ[R] (1 : T)) := by
                rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mul_one]
      rw [hl]
      exact (hPsiLeft a (σ t)).2 q
    have hRZ : ∀ q : Fin m,
        LinearMap.rTensor T (Matrix.toLin cZ cZ MZ)
            ((Ψ (LinearMap.lTensor V σ.toLinearMap (c a ⊗ₜ[R] t))).2 q) =
          ∑ k, cZ k ⊗ₜ[R] (σ t * ∑ i, algebraMap R T (MZ k i) * PZ q i a) := by
      intro q
      rw [hy2z q, map_sum]
      calc
        ∑ i, LinearMap.rTensor T (Matrix.toLin cZ cZ MZ) (cZ i ⊗ₜ[R] (σ t * PZ q i a))
            = ∑ i, ∑ k, cZ k ⊗ₜ[R]
                (algebraMap R T (MZ k i) * (σ t * PZ q i a)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [LinearMap.rTensor_tmul, Matrix.toLin_self, TensorProduct.sum_tmul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [TensorProduct.smul_tmul]
              congr 1
              exact Algebra.smul_def (MZ k i) (σ t * PZ q i a)
        _ = ∑ k, cZ k ⊗ₜ[R] (σ t * ∑ i, algebraMap R T (MZ k i) * PZ q i a) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← TensorProduct.tmul_sum]
              congr 1
              calc
                ∑ i, algebraMap R T (MZ k i) * (σ t * PZ q i a)
                    = ∑ i, σ t * (algebraMap R T (MZ k i) * PZ q i a) := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [← mul_assoc, Algebra.commutes (MZ k i) (σ t), mul_assoc]
                _ = σ t * ∑ i, algebraMap R T (MZ k i) * PZ q i a := by
                      rw [Finset.mul_sum]
    constructor
    · rw [hL1, hR1]
    · intro q
      rw [hLZ' q, hRZ q]
  have hPmain : ∀ y : V ⊗[R] T, P y := by
    intro y
    refine TensorProduct.inductionOn y ?_ ?_
    · intro x t
      have hsumP : ∀ s : Finset J,
          P (∑ a ∈ s, c.repr x a • (c a ⊗ₜ[R] t)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hP0
        | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact hPadd _ _ (hPsmul _ _ (hPure a t)) ih
      have hxsum : x ⊗ₜ[R] t =
          ∑ a ∈ (Finset.univ : Finset J), c.repr x a • (c a ⊗ₜ[R] t) := by
        calc x ⊗ₜ[R] t = (∑ a, c.repr x a • c a) ⊗ₜ[R] t := by rw [c.sum_repr x]
          _ = ∑ a, (c.repr x a • c a) ⊗ₜ[R] t := TensorProduct.sum_tmul _ _ _
          _ = ∑ a, c.repr x a • (c a ⊗ₜ[R] t) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                exact (TensorProduct.smul_tmul' (c.repr x a) (c a) t).symm
      rw [hxsum]
      exact hsumP Finset.univ
    · intro y z hy hz
      exact hPadd y z hy hz
  refine ⟨hτ, hς, ?_⟩
  intro y
  exact hPmain y

end HodgeAtoms
