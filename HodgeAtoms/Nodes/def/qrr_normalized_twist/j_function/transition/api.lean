module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.api
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.stage_correlator
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.laurentTransition
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

/-- The transition map of stages on the class of an element of `P`. -/
theorem stageTransition_mk (n : ℕ) (x : Poly Γ degx) :
    stageTransition ω degx pos n (Ideal.Quotient.mk (filtration ω degx pos (n + 1)) x) =
      Ideal.Quotient.mk (filtration ω degx pos n) x := rfl

/-- The transition map of stages sends the class of `λ⁻ᵏ` to the class of `λ⁻ᵏ`. -/
theorem stageTransition_stageLambda (n k : ℕ) :
    stageTransition ω degx pos n (stageLambda (Γ := Γ) ω degx pos (n + 1) k) =
      stageLambda ω degx pos n k := rfl

/-- The transition map of stages commutes with the sign operators. -/
theorem stageTransition_stageTwist (q : ℤ) (n : ℕ) (s : Stage ω degx pos (n + 1)) :
    stageTransition ω degx pos n (stageTwist degΓ ω degx pos q (n + 1) s) =
      stageTwist degΓ ω degx pos q n (stageTransition ω degx pos n s) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective s
  rfl

/-- Coordinates in the base change of a basis to a stage commute with the transition map. -/
theorem stageTransition_baseChange_repr {H : Type} [AddCommGroup H] [Module ℂ H] {I : Type}
    (φ : Module.Basis I ℂ H) (n : ℕ) (t : Stage ω degx pos (n + 1) ⊗[ℂ] H) (i : I) :
    stageTransition ω degx pos n ((φ.baseChange (Stage ω degx pos (n + 1))).repr t i) =
      (φ.baseChange (Stage ω degx pos n)).repr
        (TensorProduct.map (stageTransition ω degx pos n).toLinearMap LinearMap.id t) i := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul s x =>
    rw [TensorProduct.map_tmul, Module.Basis.baseChange_repr_tmul,
      Module.Basis.baseChange_repr_tmul, map_smul]
    rfl

/-- The correlators with insertions in a stage commute with the transition map. -/
theorem stageTransition_stageCorrelator {H : Type} [AddCommGroup H] [Module ℂ H] {I : Type}
    [Fintype I] (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ) {m : ℕ} (d : Γ)
    (t : Fin m → Stage ω degx pos (n + 1) ⊗[ℂ] H) (k : Fin m → ℕ) :
    stageTransition ω degx pos n (stageCorrelator degΓ ω degx pos corr φ deg (n + 1) d t k) =
      stageCorrelator degΓ ω degx pos corr φ deg n d
        (fun j => TensorProduct.map (stageTransition ω degx pos n).toLinearMap LinearMap.id (t j))
        k := by
  unfold stageCorrelator
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_list_prod, List.map_ofFn, ← Polynomial.aeval_algHom_apply,
    stageTransition_mk]
  refine congrArg (fun l : List (Stage ω degx pos n) => l.prod * _)
    (congrArg List.ofFn (funext fun j => ?_))
  exact (stageTransition_stageTwist degΓ ω degx pos _ n _).trans
    (congrArg _ (stageTransition_baseChange_repr ω degx pos φ n (t j) (i j)))

/-- The transition map of the loop module on a pure tensor with a monomial Laurent factor. -/
theorem loopTransition_single_tmul {H : Type} [AddCommGroup H] [Module ℂ H] (n : ℕ) (k : ℤ)
    (s : Stage ω degx pos (n + 1)) (x : H) :
    loopTransition ω degx pos H n
        ((HahnSeries.single k s : LaurentSeries (Stage ω degx pos (n + 1))) ⊗ₜ[ℂ] x) =
      (HahnSeries.single k (stageTransition ω degx pos n s) :
        LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] x := by
  refine (TensorProduct.map_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[ℂ] x) ?_)
  exact HahnSeries.map_single
    (⟨stageTransition ω degx pos n, map_zero _⟩ : ZeroHom (Stage ω degx pos (n + 1)) (Stage ω degx pos n))

variable {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]

/-- The terms of the twisted J-function commute with the transition maps of the loop module. -/
theorem loopTransition_jTerm (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (N : ℕ) (c : ℕ → H)
    (n : ℕ) (t : LoopStage ω degx pos H (n + 1))
    (a : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) :
    loopTransition ω degx pos H n (jTerm degΓ ω degx pos corr φ deg φdual N c (n + 1) t a) =
      jTerm degΓ ω degx pos corr φ deg φdual N c n (loopTransition ω degx pos H n t) a := by
  obtain ⟨m, d, k, i, k₀⟩ := a
  unfold jTerm
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [loopTransition_single_tmul, map_mul (stageTransition ω degx pos n), stageTransition_stageLambda,
    stageTransition_stageTwist, map_mul (stageTransition ω degx pos n),
    map_smul (stageTransition ω degx pos n), stageTransition_mk,
    stageTransition_stageCorrelator]
  have h : (fun l => TensorProduct.map (stageTransition ω degx pos n).toLinearMap LinearMap.id
      (Fin.snoc (α := fun _ => Stage ω degx pos (n + 1) ⊗[ℂ] H)
        (fun l => loopCoeff ω degx pos (n + 1) (k l : ℤ) t) (1 ⊗ₜ[ℂ] φ i) l)) =
      Fin.snoc (α := fun _ => Stage ω degx pos n ⊗[ℂ] H)
        (fun l => loopCoeff ω degx pos n (k l : ℤ) (loopTransition ω degx pos H n t))
        (1 ⊗ₜ[ℂ] φ i) := by
    refine funext fun l => ?_
    refine Fin.lastCases ?_ (fun l => ?_) l
    · rw [Fin.snoc_last, Fin.snoc_last, TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[ℂ] φ i) (map_one (stageTransition ω degx pos n))
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact loopCoeff_loopTransition ω degx pos n (k l : ℤ) t
  exact congrArg (fun v => (HahnSeries.single (-(k₀ : ℤ) - 1) (stageLambda ω degx pos n j *
    stageTwist degΓ ω degx pos (deg i : ℤ) n
      ((((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
        Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d)) *
        stageCorrelator degΓ ω degx pos corr φ deg n d v (Fin.snoc (α := fun _ => ℕ) k k₀))) :
        LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (c j * φdual i)) h

/-- The stages of the twisted J-function commute with the transition maps of the loop module, when
only finitely many terms of the upper stage are nonzero. -/
theorem loopTransition_jStage (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (N : ℕ) (c : ℕ → H)
    (n : ℕ) (t : LoopStage ω degx pos H (n + 1))
    (hf : (JIndex Γ I ∩ Function.support fun a =>
      jTerm degΓ ω degx pos corr φ deg φdual N c (n + 1) t a).Finite) :
    loopTransition ω degx pos H n (jStage degΓ ω degx pos corr φ deg φdual N c (n + 1) t) =
      jStage degΓ ω degx pos corr φ deg φdual N c n (loopTransition ω degx pos H n t) := by
  unfold jStage
  rw [map_add, map_add, loopTransition_single_tmul, map_one]
  refine congrArg _ (((loopTransition ω degx pos H n).toAddMonoidHom.map_finsum_mem' hf).trans ?_)
  exact finsum_congr fun a => finsum_congr fun _ =>
    loopTransition_jTerm degΓ ω degx pos corr φ deg φdual N c n t a

end HodgeAtoms.QRR
