module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.LinearAlgebra.Alternating.Derivation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public section

namespace HodgeAtoms

universe u

/-- Characterization of membership in `complexTypeEigenspace` for a finite-dimensional complex
vector space via the algebraic alternating derivation of multiplication by `i`. -/
theorem complexTypeEigenspace_mem_iff (W : Type u) [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (a b : ℕ) (ξ : W [⋀^Fin (a + b)]→ₗ[ℝ] ℂ) :
    ξ ∈ complexTypeEigenspace W a b ↔
      ((LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ).alternatingDerivation ξ =
        (((a : ℂ) - b) * Complex.I) • ξ := by
  let : TopologicalSpace W := moduleTopology ℝ W
  let : ContinuousAdd W := IsModuleTopology.toContinuousAdd ℝ W
  let : IsTopologicalAddGroup W := { continuous_neg := IsModuleTopology.continuous_neg ℝ W }
  let : T2Space W := by
    let b' := Module.finBasis ℝ W
    exact T2Space.of_injective_continuous b'.equivFun.injective
      (IsModuleTopology.continuous_of_linearMap b'.equivFun.toLinearMap)
  let Jc : W →L[ℝ] W :=
    ⟨(LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ,
      IsModuleTopology.continuous_of_linearMap _⟩
  show ξ ∈ (Module.End.eigenspace (Jc.alternatingDerivation (ι := Fin (a + b)) (F := ℂ))
      (((a : ℂ) - b) * Complex.I)).map ContinuousAlternatingMap.toAlternatingMapLinear ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨η, hη, rfl⟩
    have h := congrArg ContinuousAlternatingMap.toAlternatingMap
      (Module.End.mem_eigenspace_iff.mp hη)
    simpa [ContinuousLinearMap.toAlternatingMap_alternatingDerivation, Jc] using h
  · intro h
    let η := AlternatingMap.toContinuousAlternatingMap ξ
    have hη : η.toAlternatingMap = ξ := by
      rw [← AlternatingMap.toContinuousAlternatingMap_symm_apply]
      exact LinearEquiv.symm_apply_apply _ _
    refine ⟨η, Module.End.mem_eigenspace_iff.mpr ?_, hη⟩
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    rw [ContinuousLinearMap.toAlternatingMap_alternatingDerivation]
    change ((LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ).alternatingDerivation
        η.toAlternatingMap = (((a : ℂ) - b) * Complex.I) • η.toAlternatingMap
    rw [hη]
    exact h

end HodgeAtoms
