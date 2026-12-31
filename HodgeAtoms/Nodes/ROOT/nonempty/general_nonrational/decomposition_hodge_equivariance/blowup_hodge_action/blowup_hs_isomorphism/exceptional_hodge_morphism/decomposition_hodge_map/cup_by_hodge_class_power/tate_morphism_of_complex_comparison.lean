module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import Mathlib.LinearAlgebra.TensorProduct.Tower

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Shifted preservation of complex subspaces transports to the Tate-twisted Hodge
pieces when the coefficient comparisons identify those subspaces with the pieces. -/
@[blueprint "tate_morphism_of_complex_comparison"]
theorem tateMorphismOfComplexComparison
    {V V' W W' : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (k l : ℕ) (D : RationalHodgeStructure V) (D' : RationalHodgeStructure V')
    (f : V →ₗ[ℚ] V') (g : W →ₗ[ℂ] W')
    (φ : (ℂ ⊗[ℚ] V) →ₗ[ℂ] W) (φ' : (ℂ ⊗[ℚ] V') →ₗ[ℂ] W')
    (j : V → W) (j' : V' → W')
    (hφ : ∀ z x, φ (z ⊗ₜ[ℚ] x) = z • j x)
    (hφ' : ∀ z x, φ' (z ⊗ₜ[ℚ] x) = z • j' x)
    (hCoeff : ∀ x, j' (f x) = g (j x))
    (P : ∀ a b : ℕ, a + b = k → Submodule ℂ W)
    (Q : ∀ a b : ℕ, a + b = 2 * l + k → Submodule ℂ W')
    (hP : ∀ (a b : ℕ) hab, D.piece ((a : ℤ), (b : ℤ)) = (P a b hab).comap φ)
    (hZero : ∀ pq : ℤ × ℤ, pq.1 < 0 ∨ pq.2 < 0 ∨ pq.1 + pq.2 ≠ (k : ℤ) → D.piece pq = ⊥)
    (hQ : ∀ (a b : ℕ) hab, D'.piece ((a : ℤ), (b : ℤ)) = (Q a b hab).comap φ')
    (hType : ∀ (a b : ℕ) hab, (P a b hab).map g ≤ Q (a + l) (b + l) (by omega)) :
    ∀ pq : ℤ × ℤ, ((TwistInvariance.tateTwist D (-(l : ℤ))).piece pq).map (f.baseChange ℂ) ≤
      D'.piece pq := by
  have hComm : φ'.comp (f.baseChange ℂ) = g.comp φ := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul z x =>
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, hφ, hφ', hCoeff, map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro pq
  let p := pq.1 + -(l : ℤ)
  let q := pq.2 + -(l : ℤ)
  change (D.piece (p, q)).map (f.baseChange ℂ) ≤ D'.piece pq
  by_cases h : p < 0 ∨ q < 0 ∨ p + q ≠ (k : ℤ)
  · rw [hZero (p, q) h, Submodule.map_bot]
    exact bot_le
  · let a := p.toNat
    let b := q.toNat
    have ha : (a : ℤ) = p := Int.toNat_of_nonneg (by omega)
    have hb : (b : ℤ) = q := Int.toNat_of_nonneg (by omega)
    have hab : a + b = k := by omega
    have ht : (a + l) + (b + l) = 2 * l + k := by omega
    have hs : (p, q) = ((a : ℤ), (b : ℤ)) := Prod.ext ha.symm hb.symm
    have hd : pq = (((a + l : ℕ) : ℤ), ((b + l : ℕ) : ℤ)) := by
      dsimp [p] at ha
      dsimp [q] at hb
      exact Prod.ext (by omega) (by omega)
    rw [hs, hP a b hab, hd, hQ (a + l) (b + l) ht]
    apply (Submodule.map_le_iff_le_comap).2
    intro x hx
    change φ' (f.baseChange ℂ x) ∈ Q (a + l) (b + l) ht
    have h := DFunLike.congr_fun hComm x
    simp only [LinearMap.comp_apply] at h
    rw [h]
    exact hType a b hab (Submodule.mem_map_of_mem hx)

end HodgeAtoms
