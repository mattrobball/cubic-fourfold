module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fibre_choices

public section
namespace HodgeAtoms
open QRR Finset
open scoped TensorProduct Classical

/-- Expand the central correlator with a specified last marking and a predicate
on each of the independent choices of inputs. -/
theorem bigJFixed_matched_corr {Γ J I H C U : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Fintype I] [Fintype U] [AddCommGroup H] [Module ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ →+ ℤ) (n : ℕ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ)
    (corr : ∀ m : ℕ, C → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (e : C) (s : ℕ) (k : Fin (s+1) → ℕ)
    (g : Fin s → U → EulerStage ω degx pos n ⊗[ℂ] H)
    (P : Fin s → U → Prop)
    (F : I → EulerStage ω degx pos n →+ EulerStage ω degx pos n) :
    let S := EulerStage ω degx pos n
    let T := fun q => eulerStageTwist ω degx pos degΓ q n
    let repr := (φ.baseChange S).repr
    (∑ r, F r (∑ h : Fin s → U, if ∀ i, P i (h i) then
      eulerStageCorrelator ω degx pos degΓ corr φ deg n e
        (Fin.snoc (α := fun _ => S ⊗[ℂ] H) (fun i => g i (h i)) (1 ⊗ₜ[ℂ] φ r)) k else 0)) =
    ∑ u : Fin (s+1) → I, F (u (Fin.last s))
      ((List.ofFn fun i : Fin s => T (∑ l : Fin s, if l < i then (deg (u l.castSucc) : ℤ) else 0)
        (∑ z, if P i z then repr (g i z) (u i.castSucc) else 0)).prod *
        laurentToEulerStage ω degx pos n (corr (s+1) e (fun i => φ (u i)) k)) := by
  intro S T repr
  let B (u : Fin (s+1) → I) (i : Fin s) (z : U) :=
    T (∑ l : Fin s, if l < i then (deg (u l.castSucc) : ℤ) else 0)
      (repr (g i z) (u i.castSucc))
  let a (u : Fin (s+1) → I) :=
    laurentToEulerStage ω degx pos n (corr (s+1) e (fun i => φ (u i)) k)
  have step (h : Fin s → U) :
      (∑ r, F r (if ∀ i, P i (h i) then
        eulerStageCorrelator ω degx pos degΓ corr φ deg n e
          (Fin.snoc (α := fun _ => S ⊗[ℂ] H) (fun i => g i (h i)) (1 ⊗ₜ[ℂ] φ r)) k else 0)) =
      ∑ u, F (u (Fin.last s))
        ((List.ofFn fun i => if P i (h i) then B u i (h i) else 0).prod * a u) := by
    by_cases hp : ∀ i, P i (h i)
    · simp only [ite_eq_left hp, ite_eq_left (hp _), eulerStageCorrelator_def, map_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_eq_single (u (Fin.last s))]
      · rw [List.ofFn_succ_last,List.prod_append,List.prod_singleton,Fin.snoc_last,
          Module.Basis.baseChange_repr_tmul,Module.Basis.repr_self,Finsupp.single_eq_same,
          one_smul,map_one,mul_one]
        refine congrArg (F _) (congrArg (· * a u) (congrArg List.prod (congrArg List.ofFn ?_)))
        funext i
        rw [Fin.snoc_castSucc,Fin.sum_univ_castSucc]
        simp [B,T,repr,S,not_lt.mpr (Fin.castSucc_lt_last i).le]
      · intro r _ hr
        rw [List.ofFn_succ_last,List.prod_append,List.prod_singleton,Fin.snoc_last,
          Module.Basis.baseChange_repr_tmul,Module.Basis.repr_self,Finsupp.single_eq_of_ne (Ne.symm hr),
          zero_smul,map_zero,mul_zero,zero_mul,map_zero]
      · simp
    · simp only [ite_eq_right hp,map_zero,sum_const_zero]
      obtain ⟨i,hi⟩ := not_forall.mp hp
      symm
      refine sum_eq_zero fun u _ => ?_
      rw [List.prod_eq_zero (List.mem_ofFn.mpr ⟨i,ite_eq_right hi⟩),zero_mul,map_zero]
  simp only [map_sum]
  rw [sum_comm]
  simp_rw [step]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [map_sum,apply_ite (T _),map_zero,bigJFixed_prod_choices,sum_mul]
  rfl

end HodgeAtoms
