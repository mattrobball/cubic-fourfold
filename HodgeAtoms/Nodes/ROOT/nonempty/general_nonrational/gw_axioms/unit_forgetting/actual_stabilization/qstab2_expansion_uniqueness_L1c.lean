module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

public noncomputable section

namespace HodgeAtoms

universe u

/-- Coordinate shear: for a unit `u`, the map `(x0, x1) ↦ (u x0, v1 x0 + x1)` is an
automorphism of `A²` sending `(1, 0)` to `(u, v1)`. -/
lemma exists_linearEquiv_shear {A : Type u} [CommRing A] (u : A) (hu : IsUnit u) (v1 : A) :
    ∃ T : (Fin 2 → A) ≃ₗ[A] (Fin 2 → A),
      T (Pi.single 0 1) = fun i => if i = 0 then u else v1 := by
  -- proof: shear matrix [[u, 0], [v1, 1]] with inverse [[u⁻¹, 0], [-v1 u⁻¹, 1]]
  obtain ⟨w, rfl⟩ := hu
  let F : (Fin 2 → A) →ₗ[A] (Fin 2 → A) :=
    { toFun := fun x => fun i => if i = 0 then w * x 0 else v1 * x 0 + x 1
      map_add' := by intro x y; funext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro a x; funext i; fin_cases i <;> simp <;> ring }
  let G : (Fin 2 → A) →ₗ[A] (Fin 2 → A) :=
    { toFun := fun y => fun i => if i = 0 then ↑w⁻¹ * y 0 else y 1 - v1 * (↑w⁻¹ * y 0)
      map_add' := by intro x y; funext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro a x; funext i; fin_cases i <;> simp <;> ring }
  have hGF : F.comp G = LinearMap.id := by
    apply LinearMap.ext; intro y; funext i; fin_cases i <;> simp [F, G]
  have hFG : G.comp F = LinearMap.id := by
    apply LinearMap.ext; intro x; funext i; fin_cases i <;> simp [F, G]
  refine ⟨LinearEquiv.ofLinearMap F G hGF hFG, ?_⟩
  simp only [LinearEquiv.coe_ofLinearMap]
  funext i; fin_cases i <;> simp [F]

/-- **L1c (1), the algebraic basis step.** Let `A` be a commutative ring, `E` an `A`-module with
a basis `b : Fin 2 → E`, and `v : Fin 2 → A` a coordinate vector whose first coordinate is a unit
of `A`. Then `∑ i, v i • b i` is the first vector of a basis `c` of `E`. -/
theorem exists_basis_with_first_of_isUnit {A : Type u} [CommRing A]
    {E : Type u} [AddCommGroup E] [Module A E] (b : Module.Basis (Fin 2) A E) (v : Fin 2 → A)
    (h0 : IsUnit (v 0)) :
    ∃ c : Module.Basis (Fin 2) A E, c 0 = ∑ i, v i • b i := by
  obtain ⟨T, hT⟩ := exists_linearEquiv_shear (v 0) h0 (v 1)
  have hfun : (fun i : Fin 2 => if i = 0 then v 0 else v 1) = v := by
    funext i; fin_cases i <;> simp
  rw [hfun] at hT
  let e : E ≃ₗ[A] (Fin 2 → A) := b.equivFun.trans T.symm
  refine ⟨Module.Basis.ofEquivFun e, ?_⟩
  have h0' : Module.Basis.ofEquivFun e 0 = e.symm (Pi.single 0 1) := by
    rw [Module.Basis.coe_ofEquivFun]
  have hsymm : e.symm (Pi.single 0 1) = b.equivFun.symm (T (Pi.single 0 1)) := rfl
  rw [h0', hsymm, hT, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]

end HodgeAtoms
