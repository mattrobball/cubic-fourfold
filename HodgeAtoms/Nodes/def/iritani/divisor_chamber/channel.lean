module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents

public section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms

/-- Reinsert the inverse parameter exponent along the ray s. The additive
coordinate t splits the ray and vanishes on the ambient curve classes. -/
theorem ordinaryFourierSolutionValue_channel (Y : SmoothProjectiveComplexVariety)
    {L J D : Type} [AddCommGroup L] [LinearOrder J] (bulk : J → ℤ)
    (s : L) (t : L →+ ℤ) (hs : t s = 1)
    (push : effectiveNumericalCurveClasses Y.structureMap → L)
    (rd : effectiveNumericalCurveClasses Y.structureMap → ℤ)
    (hp : ∀ d, t (push d) = 0)
    (coord : D → L) (hi : Function.Injective coord) (hc : ∀ d, t (coord d) = 0)
    (hf : ∀ l, {d | coord d = l}.Finite)
    (τ : L × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hflat : ∀ (x : L × ℤ) m, t x.1 ≠ 0 → τ x m = 0 ∧ v x m = 0)
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hoff : ∀ l, (¬∃ u : D × ℤ, coord u.1 + u.2 • s = l) → ∀ m z, out l m z = 0)
    (h : OrdinaryFourierSolutionValue Y bulk (fun d => (push d, rd d)) (fun _ => 1) τ v
      (fun x m z => ∑ d ∈ (hf x.1).toFinset, out (coord d + (-x.2) • s) m z)) :
    OrdinaryFourierSolutionValue Y bulk (fun d => push d - rd d • s) (fun _ => 1)
      (fun l => τ (l - t l • s, -t l)) (fun l => v (l - t l • s, -t l)) out := by
  classical
  let e : L →+ L × ℤ :=
    { toFun := fun l => (l - t l • s, -t l)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [map_add, add_smul, Prod.mk_add_mk, Prod.mk.injEq]
        constructor <;> abel }
  have he (l : L) : e l = (l - t l • s, -t l) := rfl
  have hsub (x : L) (k : ℤ) (hx : t x = 0) : e (x - k • s) = (x,k) := by
    simp [he, map_zsmul, hx, hs, neg_smul]
  have hn (x : L × ℤ) (hx : x ∉ Set.range e) : t x.1 ≠ 0 := by
    intro h0
    exact hx ⟨x.1 - x.2 • s, hsub _ _ h0⟩
  have hinj : Function.Injective e := by
    intro x y hxy
    have ha := congrArg (fun u : L × ℤ => u.1 - u.2 • s) hxy
    simpa [he, neg_smul] using ha
  have hex : (fun d => (push d, rd d)) = (fun d => e (push d - rd d • s)) :=
    funext fun d => (hsub _ _ (hp d)).symm
  rw [hex] at h
  have hr := ordinaryFourierSolutionValue_restrict Y bulk _ (fun _ => 1) e hinj
    (τ' := τ) (v' := v) (fun x hx => funext fun m => (hflat x m (hn x hx)).1)
    (fun x hx => funext fun m => (hflat x m (hn x hx)).2) h
  have hout : (fun x : L × ℤ => fun m z =>
      ∑ d ∈ (hf x.1).toFinset, out (coord d + (-x.2) • s) m z) ∘ e = out := by
    funext l m z
    by_cases hl : ∃ u : D × ℤ, coord u.1 + u.2 • s = l
    · obtain ⟨⟨d,k⟩,rfl⟩ := hl
      have heq : e (coord d + k • s) = (coord d,-k) := by
        simpa only [neg_smul, sub_neg_eq_add] using hsub (coord d) (-k) (hc d)
      rw [Function.comp_apply, heq]
      dsimp only
      rw [Finset.sum_eq_single_of_mem d ((hf _).mem_toFinset.mpr rfl)]
      · rw [neg_neg]
      · intro b hb hne
        exact (hne (hi ((hf _).mem_toFinset.mp hb))).elim
    · rw [hoff l hl m z, Function.comp_apply]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd' : coord d = l - t l • s := (hf _).mem_toFinset.mp hd
      exact (hl ⟨(d,t l), by simp [hd']⟩).elim
  rw [hout] at hr
  exact hr

end HodgeAtoms
