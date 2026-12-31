module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
public import Mathlib.Algebra.Module.Equiv.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- The linear equivalence between the character lattices of the `ULift`-indexed and
plain rank-one split tori. -/
noncomputable def uliftFinOneLinearEquiv :
    (Fin 1 → ℤ) ≃ₗ[ℤ] (ULift.{0} (Fin 1) → ℤ) :=
  LinearEquiv.funCongrLeft ℤ ℤ
    (Equiv.ulift.{0, 0} : ULift.{0} (Fin 1) ≃ Fin 1)

/-- The rank-one split torus over `ℂ` with index type `ULift (Fin 1)` is isomorphic to
the rank-one split torus with index type `Fin 1`. -/
noncomputable def uliftFinOneTorusIso :
    TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1)) ≅
      TauCeti.SplitTorus.groupScheme ℂ (Fin 1) where
  hom := TauCeti.SplitTorus.ofLinearMap ℂ uliftFinOneLinearEquiv.toLinearMap
  inv := TauCeti.SplitTorus.ofLinearMap ℂ uliftFinOneLinearEquiv.symm.toLinearMap
  hom_inv_id := by
    rw [TauCeti.SplitTorus.ofLinearMap_comp]
    have h : uliftFinOneLinearEquiv.toLinearMap.comp
        uliftFinOneLinearEquiv.symm.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [h, TauCeti.SplitTorus.ofLinearMap_id]
  inv_hom_id := by
    rw [TauCeti.SplitTorus.ofLinearMap_comp]
    have h : uliftFinOneLinearEquiv.symm.toLinearMap.comp
        uliftFinOneLinearEquiv.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [h, TauCeti.SplitTorus.ofLinearMap_id]

/-- Transporting the power coordinate from the `Fin 1` torus point to the
`ULift (Fin 1)` torus point preserves the unit. -/
theorem closedPointAction_ulift_coordinate (t : ℂˣ) :
    TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (sigma := ULift.{0} (Fin 1))
        (ClosedPointAction.baseIso.hom ≫
          (ClosedPointAction.pointsEquiv.symm t ≫
            (uliftFinOneTorusIso.inv).hom.hom)) ⟨0⟩ = t := by
  let p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X :=
    ClosedPointAction.baseIso.hom ≫ ClosedPointAction.pointsEquiv.symm t
  have hp : ∀ j : Fin 1,
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (sigma := Fin 1) p j = t := by
    intro j
    fin_cases j
    simpa [p] using
      ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm t
  change TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (sigma := ULift.{0} (Fin 1))
      (p ≫ (TauCeti.SplitTorus.ofLinearMap ℂ
        uliftFinOneLinearEquiv.symm.toLinearMap).hom.hom) ⟨0⟩ = t
  rw [TauCeti.SplitTorus.schemePointsMulEquiv_ofLinearMap]
  have hsingle : (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).symm
      (uliftFinOneLinearEquiv.symm.toLinearMap
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{0} (Fin 1))
          (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) 1))) =
      Finsupp.single (0 : Fin 1) 1 := by
    refine Finsupp.ext fun k => ?_
    rw [Subsingleton.elim k 0]
    simp [uliftFinOneLinearEquiv, LinearMap.funLeft_apply]
  rw [hsingle, Finsupp.prod_single_index (by simp), zpow_one]
  exact hp 0

end HodgeAtoms
