module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.Poly
import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.UniformSpace.Basic

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR





variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)




variable [LinearOrder J] (degΓ : Γ →+ ℤ)



theorem extBasis_empty :
    (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra ∅ = 1 := by
  simp [ExteriorAlgebra.basis_apply, ExteriorAlgebra.ιMulti_family]
  rfl

theorem extBasis_singleton (o : {j : J // Odd (degx j)}) :
    (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra {o} =
      ExteriorAlgebra.ι ℂ (Finsupp.single o (1 : ℂ)) := by
  have h : ∀ t : Finset {j : J // Odd (degx j)},
      (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra t =
        (t.sort.map fun x => ExteriorAlgebra.ι ℂ (Finsupp.single x (1 : ℂ))).prod := by
    intro t
    rw [ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family,
      ExteriorAlgebra.ιMulti_apply, ← Finset.listMap_orderEmbOfFin_finRange t rfl, List.map_map,
      List.ofFn_eq_map]
    rfl
  rw [h]
  simp





end HodgeAtoms.QRR
