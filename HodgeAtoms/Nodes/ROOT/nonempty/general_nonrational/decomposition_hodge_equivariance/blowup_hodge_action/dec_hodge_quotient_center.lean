module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.prod_rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.pi_rational_hodge_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.prod_rational_hodge_structure.api

public section

noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- The center inclusion/projection clause of `dec_hodge_quotient`, for a general
family `D j` of rational Hodge structures on `HZ`: with
`DE := prodRationalHodgeStructure DX (piRationalHodgeStructure D)`, the `j`-th
center inclusion `inclZj` and projection `projZj` (as in `dec_hodge_quotient`)
satisfy `projZj.comp inclZj = id`, `inclZj` is injective, `projZj` is surjective,
and both maps preserve every Hodge piece after base change to `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient_center"]
theorem dec_hodge_quotient_center
    {HX HZ : Type*} [AddCommGroup HX] [AddCommGroup HZ]
    [Module ℚ HX] [Module ℚ HZ]
    [FiniteDimensional ℚ HX] [FiniteDimensional ℚ HZ]
    {m : ℕ} (DX : RationalHodgeStructure HX)
    (D : Fin m → RationalHodgeStructure HZ) :
    let DE := prodRationalHodgeStructure DX (piRationalHodgeStructure D)
    ∀ j : Fin m,
      let inclZj : HZ →ₗ[ℚ] (HX × (Fin m → HZ)) :=
        (LinearMap.inr ℚ HX (Fin m → HZ)).comp
          (LinearMap.single ℚ (fun _ : Fin m => HZ) j)
      let projZj : (HX × (Fin m → HZ)) →ₗ[ℚ] HZ :=
        (LinearMap.proj (R := ℚ) (φ := fun _ : Fin m => HZ) j).comp
          (LinearMap.snd ℚ HX (Fin m → HZ))
      (projZj).comp inclZj = LinearMap.id ∧
      Function.Injective inclZj ∧
      Function.Surjective projZj ∧
      (∀ pq : ℤ × ℤ,
        ((D j).piece pq).map (inclZj.baseChange ℂ) ≤ DE.piece pq) ∧
      (∀ pq : ℤ × ℤ,
        (DE.piece pq).map (projZj.baseChange ℂ) ≤ (D j).piece pq) := by
  intro DE j inclZj projZj
  have hincl : inclZj =
      (LinearMap.inr ℚ HX (Fin m → HZ)).comp
        (LinearMap.single ℚ (fun _ : Fin m => HZ) j) := rfl
  have hproj : projZj =
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin m => HZ) j).comp
        (LinearMap.snd ℚ HX (Fin m → HZ)) := rfl
  have hid : projZj.comp inclZj = LinearMap.id := by
    rw [hincl, hproj]
    apply LinearMap.ext
    intro z
    simp
  have hleft : Function.LeftInverse projZj inclZj := fun z => by
    have h := LinearMap.congr_fun hid z
    simpa using h
  have hinj : Function.Injective inclZj := hleft.injective
  have hsurj : Function.Surjective projZj := hleft.surjective
  have hfst : ∀ x : ℂ ⊗[ℚ] HZ,
      (TensorProduct.prodRight ℚ ℂ ℂ HX (Fin m → HZ) (inclZj.baseChange ℂ x)).1 = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c z => simp [hincl]
    | add x y hx hy => simp [map_add, hx, hy]
  have hcoord : ∀ (i : Fin m) (x : ℂ ⊗[ℚ] HZ),
      TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin m => HZ)
          ((TensorProduct.prodRight ℚ ℂ ℂ HX (Fin m → HZ) (inclZj.baseChange ℂ x)).2) i =
        if i = j then x else 0 := by
    intro i x
    induction x using TensorProduct.inductionOn with
    | tmul c z =>
      by_cases h : i = j <;> simp [hincl, h]
    | add x y hx hy =>
      by_cases h : i = j
      · subst h
        simp only [map_add, Prod.snd_add, Pi.add_apply, hx, hy]
        simp
      · simp only [map_add, Prod.snd_add, Pi.add_apply, hx, hy, h, ↓reduceIte]
        simp
  have hprojcoord : ∀ y : ℂ ⊗[ℚ] (HX × (Fin m → HZ)),
      TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin m => HZ)
          ((TensorProduct.prodRight ℚ ℂ ℂ HX (Fin m → HZ) y).2) j =
        projZj.baseChange ℂ y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c af =>
      rcases af with ⟨a, f⟩
      simp [hproj]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, Prod.snd_add, Pi.add_apply, hy₁, hy₂]
  refine ⟨hid, hinj, hsurj, ?_, ?_⟩
  · intro pq y hy
    rcases hy with ⟨x, hx, rfl⟩
    show inclZj.baseChange ℂ x ∈
      (prodRationalHodgeStructure DX (piRationalHodgeStructure D)).piece pq
    rw [prodPiRationalHodgeStructure_piece_mem]
    refine ⟨?_, ?_⟩
    · rw [hfst x]
      exact Submodule.zero_mem _
    · intro i
      rw [hcoord i x]
      by_cases h : i = j
      · subst h
        simp only [↓reduceIte]
        exact hx
      · simp only [h, ↓reduceIte]
        exact Submodule.zero_mem _
  · intro pq y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx' : x ∈ (prodRationalHodgeStructure DX (piRationalHodgeStructure D)).piece pq :=
      hx
    rw [← hprojcoord x]
    exact (prodPiRationalHodgeStructure_piece_mem DX D pq x).mp hx' |>.2 j

end HodgeAtoms

end
