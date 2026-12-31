module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_value_def.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.support
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_basis

public section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms

/-- If the primary parameter has zero constant term, all positive marked
degrees vanish, so the convergent solution is the ordinary solution. -/
theorem ordinaryFourierSolutionValue_of_convergent_zero (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulk : J → ℤ)
    (ex : effectiveNumericalCurveClasses Y.structureMap → L)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : τ 0 0 = 0) (h : OrdinaryFourierSolutionConvergentValue Y bulk ex τ v out) :
    OrdinaryFourierSolutionValue Y bulk ex (fun _ => 1) τ v out := by
  classical
  obtain ⟨parts, hp, hs⟩ := (ordinaryFourierSolutionConvergentValue_iff Y bulk ex τ v out).mp h
  let e := AddMonoidHom.inl L ℕ
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have mem (x : L × ℕ) : x ∈ (AddMonoidHom.mrange e) ↔ x.2 = 0 := by
    constructor
    · rintro ⟨l, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
  have ht (l : L × ℕ) (m : J →₀ ℕ) :
      (if l.2 = (if l.1 = 0 ∧ m = 0 then 1 else 0) then τ l.1 m else 0) =
        if l.2 = 0 then τ l.1 m else 0 := by
    by_cases h0 : l.1 = 0 ∧ m = 0
    · simp [h0.1, h0.2, hτ]
    · rw [if_neg h0]
  simp_rw [ht] at hp
  have hz (l : L) (m : J →₀ ℕ) (z : ℤ) (n : ℕ) (hn : n ≠ 0) : parts (l,n) m z = 0 := by
    refine ordinaryFourierSolutionValue_eq_zero_of_not_mem Y bulk (AddMonoidHom.mrange e)
      (fun d => (ex d, (0 : ℕ))) (fun d => ⟨ex d, rfl⟩) (fun _ => 1) _ ?_ _ ?_ parts hp
      (l,n) m z (fun h => hn ((mem _).mp h))
    · intro x m hx
      exact if_neg (fun h => hx ((mem x).mpr h))
    · intro x m hx
      exact if_neg (fun h => hx ((mem x).mpr h))
  have hout : out = parts ∘ e := by
    obtain ⟨N,b,_,_⟩ := exists_homogeneous_basis_ordinaryCohomologyRing Y
    funext l m z
    apply b.ext_elem
    intro i
    have hsum := hs l m z (b.coord i)
    apply hsum.unique
    exact hasSum_single (f := fun n => b.coord i (parts (l,n) m z)) 0
      (fun n hn => by rw [hz l m z n hn, map_zero])
  rw [hout]
  have hu := ordinaryFourierSolutionValue_restrict Y bulk ex (fun _ => 1) e he
    (τ' := fun x m => if x.2 = 0 then τ x.1 m else 0)
    (v' := fun x m => if x.2 = 0 then v x.1 m else 0)
    (fun x hx => funext fun m => if_neg (fun h => hx ((mem x).mpr h)))
    (fun x hx => funext fun m => if_neg (fun h => hx ((mem x).mpr h))) hp
  simpa [Function.comp_def, e] using hu

end HodgeAtoms
