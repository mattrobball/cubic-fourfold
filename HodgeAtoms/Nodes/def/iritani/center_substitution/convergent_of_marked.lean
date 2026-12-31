module

public import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_value_def.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents

public noncomputable section

open scoped Classical
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- An integer mark recording occurrences of the constant primary insertion
can be summed over the natural numbers in the convergent solution. -/
theorem ordinaryFourierSolutionConvergentValue_of_marked
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (parts : L × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y bulkDegree (fun d => (exponent d, (0 : ℤ))) (fun _ => 1)
      (fun l m => if l.2 = ↑(if l.1 = 0 ∧ m = 0 then 1 else 0 : ℕ) then τ l.1 m else 0)
      (fun l m => if l.2 = 0 then v l.1 m else 0) parts)
    (hs : ∀ l m z (coordinate : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ),
      HasSum (fun n : ℕ => coordinate (parts (l, n) m z)) (coordinate (out l m z))) :
    OrdinaryFourierSolutionConvergentValue Y bulkDegree exponent τ v out := by
  let e : L × ℕ →+ L × ℤ :=
    { toFun := fun l => (l.1, l.2)
      map_zero' := rfl
      map_add' := fun x y => Prod.ext rfl (Nat.cast_add x.2 y.2) }
  have he : Function.Injective e := fun x y (hxy : (x.1, (x.2 : ℤ)) = (y.1, (y.2 : ℤ))) =>
    Prod.ext (Prod.ext_iff.mp hxy).1 (Int.ofNat_inj.mp (Prod.ext_iff.mp hxy).2)
  have hn (l : L × ℤ) (hl : l ∉ Set.range e) (k : ℕ) : l.2 ≠ ↑k :=
    fun hk => hl ⟨(l.1, k), Prod.ext rfl hk.symm⟩
  refine (ordinaryFourierSolutionConvergentValue_iff Y bulkDegree exponent τ v out).mpr
    ⟨parts ∘ e, ?_, hs⟩
  have hv := ordinaryFourierSolutionValue_restrict Y bulkDegree (fun d => (exponent d, (0 : ℕ)))
    (fun _ => 1) e he (τ' := fun l m =>
      if l.2 = ↑(if l.1 = 0 ∧ m = 0 then 1 else 0 : ℕ) then τ l.1 m else 0)
    (v' := fun l m => if l.2 = 0 then v l.1 m else 0) (out' := parts)
    (fun l hl => funext fun m => ite_eq_right (hn l hl _))
    (fun l hl => funext fun m => ite_eq_right (hn l hl 0)) h
  have ee (l : L × ℕ) : e l = (l.1, (l.2 : ℤ)) := rfl
  simpa only [Function.comp_def, ee,
    Int.ofNat_inj, Int.natCast_eq_zero] using hv

end HodgeAtoms
