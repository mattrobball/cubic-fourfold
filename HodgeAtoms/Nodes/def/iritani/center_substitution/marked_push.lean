module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import Mathlib.Analysis.SpecialFunctions.Exponential
import HodgeAtoms.Nodes.«def».iritani.center_substitution.pushed_pair
import Mathlib.Topology.Algebra.InfiniteSum.Ring

public section

open scoped Classical
open Polynomial

namespace HodgeAtoms

variable {G G' M M' : Type*} [AddCommMonoid G] [AddCommMonoid G']
    [AddCommMonoid M] [AddCommMonoid M'] {T : TwistData G} {T' : TwistData G'}
    {U : TwistData M} {U' : TwistData M'}
    (Φ : TwistKernel T T') (Ψ : TwistKernel U U')
    (e : M ≃+ G × ℤ) (e' : M' ≃+ G' × ℤ)
    (hker : ∀ p q, Ψ.ker p q = if (e p).2 = (e' q).2 then Φ.ker (e p).1 (e' q).1 else 0)
    (hsrc : ∀ q, Ψ.src q = (Φ.src (e' q).1).image (fun p => e.symm (p, (e' q).2)))

include hker hsrc

/-- Restricting the marked kernel sum to a slice gives the original kernel
sum applied to the same slice of the source. -/
theorem TwistKernel.marked_sum {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : M → V) (q : G') (n : ℤ) :
    ∑ x ∈ Ψ.src (e'.symm (q, n)), Ψ.ker x (e'.symm (q, n)) • v x =
      ∑ p ∈ Φ.src q, Φ.ker p q • v (e.symm (p, n)) := by
  have hi : Function.Injective (fun p : G => e.symm (p, n)) :=
    fun _ _ h => congrArg Prod.fst (e.symm.injective h)
  rw [hsrc, e'.apply_symm_apply, Finset.sum_image hi.injOn]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [hker, AddEquiv.apply_symm_apply, if_true]

/-- Push a marked factor pair and its convergent value together. In every
linear coordinate the sum over the marks commutes with this substitution. -/
theorem FactorPair.hasSum_marked_push {D I H : Type*}
    [LinearOrder I] [Ring H] [Module ℂ H] [AddCommMonoid D] [Fintype I]
    {Hc : ℤ → Submodule ℂ H} {wt rk : M →+ ℤ} {wt' : M' →+ ℤ}
    {E : D → TwistSeries U} {E' : D → TwistSeries U'}
    {S : I → D × (I →₀ ℕ) → ℕ → H} {b : Module.Basis I ℂ H} {deg : I → ℤ} {wD : D → ℤ}
    (h : SolutionData U Hc wt rk E S b deg wD)
    (hwt : ∀ p q, p ∈ U.K → Ψ.ker p q ≠ 0 → wt p = wt' q)
    (hzero : ∀ p, p ∈ U.K → Ψ.ker p 0 ≠ 0 → p = 0) (hE : ∀ d, Ψ.hom (E d) = E' d)
    {c : ℂ} {τ : M → H} {v : M → H[X]} (hp : FactorPair U Hc wt c τ v)
    (q : G') (hq : ∀ n : ℕ, e'.symm (q, (n : ℤ)) ∈ U'.K ∧ U'.good (e'.symm (q, n)))
    (z : ℤ) (coord : H →ₗ[ℂ] ℂ) (out : G → H)
    (hv : ∀ p ∈ Φ.src q, HasSum
      (fun n : ℕ => coord (familyValue U E S b τ v (e.symm (p, n)) z)) (coord (out p))) :
    let τ' : M' → H := fun y => if y ∈ U'.K ∧ U'.good y then
      ∑ x ∈ Ψ.src y, Ψ.ker x y • τ x else 0
    let v' : M' → H[X] := fun y => if y ∈ U'.K ∧ U'.good y then
      ∑ x ∈ Ψ.src y, Ψ.ker x y • v x else 0
    FactorPair U' Hc wt' c τ' v' ∧
    HasSum (fun n : ℕ => coord (familyValue U' E' S b τ' v' (e'.symm (q, n)) z))
      (coord (∑ p ∈ Φ.src q, Φ.ker p q • out p)) := by
  intro τ' v'
  obtain ⟨hp', hval⟩ := FactorPair.push_formula h Ψ hwt hzero hE hp
  refine ⟨hp', ?_⟩
  have he (n : ℕ) : familyValue U' E' S b τ' v' (e'.symm (q, n)) z =
      ∑ p ∈ Φ.src q, Φ.ker p q • familyValue U E S b τ v (e.symm (p, n)) z := by
    exact (hval _ (hq n).1 (hq n).2 z).trans
      (TwistKernel.marked_sum Φ Ψ e e' hker hsrc (fun x => familyValue U E S b τ v x z) q n)
  simp only [he, map_sum, map_smul, smul_eq_mul]
  exact hasSum_sum fun p hmem => (hv p hmem).mul_left (Φ.ker p q)

end HodgeAtoms
