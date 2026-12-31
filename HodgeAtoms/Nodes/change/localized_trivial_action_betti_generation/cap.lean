module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.additive_lift.api

public section

namespace HodgeAtoms.Stack

variable {r : ℕ} (X : AffineEquivariantDMStack ℂ r)
    (P : Submodule (Localization (equivariantChowDenominators.{0} r)) (LocalizedEquivariantChow X))

local notation "inc" => DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i)

theorem localizedHomogeneousChowClass_mem_of_cap
    {u v : ℤ} {x : EquivariantChowGroup X u} {y : EquivariantChowGroup X v}
    (c : EquivariantChowCoefficients.{0} r)
    (h : equivariantOpCap X (equivariantChowCoefficientMap X c) (inc u x) = inc v y)
    (hx : localizedHomogeneousChowClass X u x ∈ P) :
    localizedHomogeneousChowClass X v y ∈ P := by
  rw [localizedHomogeneousChowClass_eq] at hx ⊢
  have eq := (LocalizedEquivariantChow.smul_tmul X
    (algebraMap (EquivariantChowCoefficients.{0} r) _ c) 1 (inc u x)).trans
    (LocalizedEquivariantChow.tmul_algebraMap X c 1 (inc u x))
  rw [← h, ← eq]
  exact P.smul_mem _ hx

theorem localizedHomogeneousChowClass_submodule (v : ℤ) :
    ∃ S : Submodule ℚ (EquivariantChowGroup X v), ∀ x, x ∈ S ↔
      localizedHomogeneousChowClass X v x ∈ P := by
  refine ⟨{ carrier := {x | localizedHomogeneousChowClass X v x ∈ P}
            zero_mem' := ?_
            add_mem' := ?_
            smul_mem' := ?_ }, fun _ => Iff.rfl⟩
  · intro x y hx hy
    change localizedHomogeneousChowClass X v (x+y) ∈ P
    change localizedHomogeneousChowClass X v x ∈ P at hx
    change localizedHomogeneousChowClass X v y ∈ P at hy
    rw [localizedHomogeneousChowClass_eq] at hx hy
    rw [localizedHomogeneousChowClass_eq, map_add]
    exact (LocalizedEquivariantChow.tmul_add X 1 (inc v x) (inc v y)).symm ▸
      (P.add_mem (show LocalizedEquivariantChow.tmul X 1 (inc v x) ∈ P from hx)
        (show LocalizedEquivariantChow.tmul X 1 (inc v y) ∈ P from hy))
  · change localizedHomogeneousChowClass X v 0 ∈ P
    rw [localizedHomogeneousChowClass_eq, map_zero]
    exact (LocalizedEquivariantChow.tmul_zero X 1).symm ▸ P.zero_mem
  · intro q x hx
    change localizedHomogeneousChowClass X v (q • x) ∈ P
    refine localizedHomogeneousChowClass_mem_of_cap X P (u := v) (x := x)
      (algebraMap ℚ (EquivariantChowCoefficients.{0} r) q) ?_ hx
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
    rfl

end HodgeAtoms.Stack
