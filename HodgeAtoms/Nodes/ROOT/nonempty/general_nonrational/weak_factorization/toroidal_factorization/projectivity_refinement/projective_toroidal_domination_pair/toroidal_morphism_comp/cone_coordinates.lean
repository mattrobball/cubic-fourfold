module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Regular
public import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation

/-!
# Orthant coordinates of a regular cone
-/

public section

open TauCeti.Toric

namespace HodgeAtoms

/-- In suitable coordinates of the ambient lattice, a regular cone is the positive orthant on its
rays times zero. -/
@[blueprint "exists_orthant_coordinates"]
theorem exists_orthant_coordinates {R : Type} [Finite R]
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft R)) {σ : PointedCone ℝ (R → ℝ)}
    (hσ : IsRegularCone ((Int.castAddHom ℝ).compLeft R) σ) :
    ∃ (k : Type) (_ : Finite k) (_ : Finite (ToricRay σ))
      (L : (ToricRay σ → ℤ) × (k → ℤ) ≃+ (R → ℤ))
      (LR : ((ToricRay σ → ℝ) × (k → ℝ)) ≃ₗ[ℝ] (R → ℝ)),
      (∀ x y, LR ((Int.castAddHom ℝ).compLeft (ToricRay σ) x, (Int.castAddHom ℝ).compLeft k y) =
        (Int.castAddHom ℝ).compLeft R (L (x, y))) ∧
      (∀ [DecidableEq (ToricRay σ)] (ρ : ToricRay σ), LR (Pi.single ρ 1, 0) =
        (Int.castAddHom ℝ).compLeft R (primitiveGenerator hi hσ.toIsToricCone ρ)) ∧
      PointedCone.map LR.toLinearMap
        ((PointedCone.positive ℝ (ToricRay σ → ℝ)).prod (⊥ : PointedCone ℝ (k → ℝ))) = σ := by
  classical
  have := Fintype.ofFinite R
  obtain ⟨N, b, r, hb⟩ := hσ.exists_basis
  have : Finite (ToricRay σ) := Finite.of_injective r r.injective
  have := Fintype.ofFinite (ToricRay σ)
  let k := {j : Fin N // j ∉ Set.range r}
  let e : ToricRay σ ⊕ k ≃ Fin N :=
    (Equiv.sumCongr (Equiv.ofInjective r r.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range r))
  let b' : Module.Basis (ToricRay σ ⊕ k) ℤ (R → ℤ) := b.reindex e.symm
  have hb' (ρ : ToricRay σ) : b' (.inl ρ) = b (r ρ) := by
    simp only [b', Module.Basis.reindex_apply, Equiv.symm_symm]
    rfl
  have hcard : Fintype.card (ToricRay σ ⊕ k) = Module.finrank ℝ (R → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, ← Module.finrank_eq_card_basis b',
      Module.finrank_fintype_fun_eq_card]
  let v : ToricRay σ ⊕ k → (R → ℝ) := fun j => (Int.castAddHom ℝ).compLeft R (b' j)
  have hv : LinearIndependent ℝ v := hi.linearIndependent_basis b'
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank' hcard
  let c : Module.Basis (ToricRay σ ⊕ k) ℝ (R → ℝ) := Module.Basis.mk hv hspan.ge
  let L : (ToricRay σ → ℤ) × (k → ℤ) ≃+ (R → ℤ) :=
    ((LinearEquiv.sumArrowLequivProdArrow (ToricRay σ) k ℤ ℤ).symm.trans
      b'.equivFun.symm).toAddEquiv
  let LR : ((ToricRay σ → ℝ) × (k → ℝ)) ≃ₗ[ℝ] (R → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (ToricRay σ) k ℝ ℝ).symm.trans c.equivFun.symm
  have hLR (x : ToricRay σ → ℝ) (y : k → ℝ) :
      LR (x, y) = ∑ j, (Sum.elim x y j) • v j := by
    change c.equivFun.symm ((LinearEquiv.sumArrowLequivProdArrow (ToricRay σ) k ℝ ℝ).symm (x, y)) = _
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show c j = v j from Module.Basis.mk_apply hv hspan.ge j]
      rcases j with j | j <;> rfl
  have hprim (ρ : ToricRay σ) : v (.inl ρ) =
      (Int.castAddHom ℝ).compLeft R (primitiveGenerator hi hσ.toIsToricCone ρ) :=
    congrArg ((Int.castAddHom ℝ).compLeft R) ((hb' ρ).trans
      ((hb.isPrimitiveGenerator_apply ρ).eq_primitiveGenerator hi hσ.toIsToricCone))
  refine ⟨k, inferInstance, inferInstance, L, LR, fun x y => ?_, fun ρ => ?_, ?_⟩
  · have hL : L (x, y) = ∑ j, (Sum.elim x y j) • b' j := by
      change b'.equivFun.symm ((LinearEquiv.sumArrowLequivProdArrow (ToricRay σ) k ℤ ℤ).symm (x, y)) = _
      rw [Module.Basis.equivFun_symm_apply]
      exact Finset.sum_congr rfl fun j _ => by rcases j with j | j <;> rfl
    rw [hLR, hL, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    rcases j with j | j <;> rfl
  · rw [hLR, Fintype.sum_sum_type, ← hprim ρ]
    simp [Pi.single_apply]
  · have hgen : Set.range (fun ρ : ToricRay σ => v (.inl ρ)) =
        (Int.castAddHom ℝ).compLeft R '' Set.range (primitiveGenerator hi hσ.toIsToricCone) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hprim)
    have h0 (x : ToricRay σ → ℝ) : LR (x, 0) = ∑ ρ, x ρ • v (.inl ρ) := by
      rw [hLR, Fintype.sum_sum_type]
      simp
    refine Eq.trans ?_ (hσ.toIsToricCone.hull_primitiveGenerator hi)
    rw [← hgen]
    ext w
    rw [PointedCone.mem_map, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      obtain ⟨hx, hy⟩ := Submodule.mem_prod.1 hxy
      obtain rfl : y = 0 := (Submodule.mem_bot _).1 hy
      have hx' := (PointedCone.mem_positive ℝ _).1 hx
      exact ⟨fun ρ => ⟨x ρ, hx' ρ⟩, (h0 x).symm⟩
    · rintro ⟨a, rfl⟩
      refine ⟨(fun ρ => (a ρ : ℝ), 0), Submodule.mem_prod.2
        ⟨(PointedCone.mem_positive ℝ _).2 fun ρ => (a ρ).2, zero_mem _⟩, ?_⟩
      exact h0 _

end HodgeAtoms
