module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_root
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- Select a point inducing multiplication by two on the fibre and a
nonidentity base character, given the two character evaluations. -/
theorem seidelEndChoose (u : (𝟙_ (Over S) ⟶ (T₁).X) → (𝟙_ (Over S) ⟶ (T).X))
    (v : (𝟙_ (Over S) ⟶ (T₁).X) → (𝟙_ (Over S) ⟶ (T₂).X))
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (h : ∀ (σ : ℂˣ) (t : 𝟙_ (Over S) ⟶ (T₁).X),
      TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ t) ⟨0⟩ = σ →
      ClosedPointAction.pointsEquiv (u t) = σ ^ n ∧
      TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift Bool)
        (ClosedPointAction.baseIso.hom ≫ v t) ⟨false⟩ = σ ^ m) :
    ∃ t, u t = ClosedPointAction.pointsEquiv.symm (Units.mk0 2 (by norm_num)) ∧
      TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift Bool)
        (ClosedPointAction.baseIso.hom ≫ v t) ⟨false⟩ ≠ 1 := by
  obtain ⟨σ, hn', hm'⟩ := seidelEndRoot n m hn hm
  let t : 𝟙_ (Over S) ⟶ (T₁).X := ClosedPointAction.baseIso.inv ≫
    (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (sigma := ULift (Fin 1))).symm (fun _ => σ)
  obtain ⟨h₁, h₂⟩ := h σ t (by simp [t])
  refine ⟨t, ClosedPointAction.pointsEquiv.injective ?_, by rw [h₂]; exact hm'⟩
  · rw [h₁, hn', MulEquiv.apply_symm_apply]

end HodgeAtoms
