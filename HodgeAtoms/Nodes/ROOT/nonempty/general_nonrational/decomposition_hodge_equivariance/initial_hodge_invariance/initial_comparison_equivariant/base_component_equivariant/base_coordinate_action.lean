module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- Recover the ambient and individual exceptional coordinates after scalar
extension of a rational decomposition. The index of an exceptional basis vector
may include its cohomological degree as well as its level. -/
theorem baseCoordinates_of_decomposition_action
    {VX VZ VB HX HC : Type}
    [AddCommGroup VX] [Module ℚ VX] [AddCommGroup VZ] [Module ℚ VZ]
    [AddCommGroup VB] [Module ℚ VB] [AddCommGroup HX] [Module ℂ HX]
    [AddCommGroup HC] [Module ℂ HC]
    {r : ℕ} (dec : (VX × (Fin (r - 1) → VZ)) ≃ₗ[ℚ] VB)
    (ex : (ℂ ⊗[ℚ] VX) ≃ₗ[ℂ] HX) (ez : (ℂ ⊗[ℚ] VZ) ≃ₗ[ℂ] HC)
    (g : (ℂ ⊗[ℚ] VB) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VB))
    (σX : HX ≃ₗ[ℂ] HX) (σ : HC ≃ₗ[ℂ] HC)
    {ιX ιZ : Type} (level : ιZ → Fin (r - 1)) (bX : ιX → HX) (bZ : ιZ → HC) :
    let ix := (dec.toLinearMap ∘ₗ LinearMap.inl ℚ _ _).baseChange ℂ
    let iz (l : Fin (r - 1)) := (dec.toLinearMap ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ
      LinearMap.single ℚ (fun _ => VZ) l).baseChange ℂ
    let X := ix ∘ₗ ex.symm.toLinearMap
    let Z (l) := iz l ∘ₗ ez.symm.toLinearMap
    let basisClass : ιX ⊕ ιZ → ℂ ⊗[ℚ] VB := Sum.elim (fun i => X (bX i))
      (fun i => Z (level i) (bZ i))
    (∀ u, g (X u) = X (σX u)) → (∀ l u, g (Z l u) = Z l (σ u)) →
    ∀ (v v' : (ιX ⊕ ιZ) →₀ ℂ),
      g (v.sum fun i a => a • basisClass i) = v'.sum (fun i a => a • basisClass i) →
      (σX (v.sum fun i a => Sum.elim (fun j => a • bX j) (fun _ => 0) i) =
        v'.sum fun i a => Sum.elim (fun j => a • bX j) (fun _ => 0) i) ∧
      ∀ l, σ (v.sum fun i a => Sum.elim (fun _ => 0)
        (fun j => if level j = l then a • bZ j else 0) i) =
        v'.sum fun i a => Sum.elim (fun _ => 0)
          (fun j => if level j = l then a • bZ j else 0) i := by
  intro ix iz X Z basisClass hX hZ v v' hv
  let px := LinearMap.fst ℚ _ _ ∘ₗ dec.symm.toLinearMap
  let pz (l : Fin (r - 1)) := LinearMap.proj l ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ dec.symm.toLinearMap
  let P := ex.toLinearMap ∘ₗ px.baseChange ℂ
  let Q (l) := ez.toLinearMap ∘ₗ (pz l).baseChange ℂ
  have hPX (u) : P (X u) = u := by
    have he : px ∘ₗ (dec.toLinearMap ∘ₗ LinearMap.inl ℚ _ _) = LinearMap.id := by
      ext a
      simp [px]
    change ex (px.baseChange ℂ (ix (ex.symm u))) = _
    dsimp only [ix]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, he, LinearMap.baseChange_id,
      LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  have hPZ (l u) : P (Z l u) = 0 := by
    have he : px ∘ₗ (dec.toLinearMap ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ
        LinearMap.single ℚ (fun _ => VZ) l) = 0 := by
      ext a
      simp [px]
    change ex (px.baseChange ℂ (iz l (ez.symm u))) = _
    dsimp only [iz]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, he, LinearMap.baseChange_zero,
      LinearMap.zero_apply, map_zero]
  have hQX (l u) : Q l (X u) = 0 := by
    have he : pz l ∘ₗ (dec.toLinearMap ∘ₗ LinearMap.inl ℚ _ _) = 0 := by
      ext a
      simp [pz]
    change ez ((pz l).baseChange ℂ (ix (ex.symm u))) = _
    dsimp only [ix]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, he, LinearMap.baseChange_zero,
      LinearMap.zero_apply, map_zero]
  have hQZ (l j u) : Q l (Z j u) = if j = l then u else 0 := by
    change ez ((pz l).baseChange ℂ (iz j (ez.symm u))) = _
    dsimp only [iz]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    split
    next h =>
      subst j
      have he : pz l ∘ₗ (dec.toLinearMap ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ
          LinearMap.single ℚ (fun _ => VZ) l) = LinearMap.id := by
        ext a
        simp [pz]
      rw [he, LinearMap.baseChange_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
    next h =>
      have he : pz l ∘ₗ (dec.toLinearMap ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ
          LinearMap.single ℚ (fun _ => VZ) j) = 0 := by
        ext a
        simp [pz, Pi.single_eq_of_ne (Ne.symm h)]
      rw [he, LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]
  constructor
  · have he := congrArg P hv
    simp only [Finsupp.sum, map_sum, map_smul] at he ⊢
    refine Eq.trans (Finset.sum_congr rfl ?_) (he.trans (Finset.sum_congr rfl ?_))
    · intro i _
      cases i <;> simp [basisClass, hX, hZ, hPX, hPZ]
    · intro i _
      cases i <;> simp [basisClass, hPX, hPZ]
  · intro l
    have he := congrArg (Q l) hv
    simp only [Finsupp.sum, map_sum, map_smul] at he ⊢
    refine Eq.trans (Finset.sum_congr rfl ?_) (he.trans (Finset.sum_congr rfl ?_))
    · intro i _
      cases i with
      | inl i => simp [basisClass, hX, hQX]
      | inr j => by_cases h : level j = l <;> simp [basisClass, hZ, hQZ, h]
    · intro i _
      cases i with
      | inl i => simp [basisClass, hQX]
      | inr j => by_cases h : level j = l <;> simp [basisClass, hQZ, h]

end HodgeAtoms
