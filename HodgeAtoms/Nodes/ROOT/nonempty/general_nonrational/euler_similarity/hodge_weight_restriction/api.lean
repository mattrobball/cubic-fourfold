module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Data.Sum.Interval

public section

open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- The specialized matrix formula and bijectivity condition for
`IsWeightTwoSpecializationBijective`. -/
theorem isWeightTwoSpecializationBijective_iff
    {T V VX VZ : Type} [Ring T] [Algebra ℂ T]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {m LX LXt LZ : ℕ}
    (z : T) (σ₀ : T →ₐ[ℂ] T) (hz : σ₀ z = z)
    (cV : Module.Basis (Fin LXt) ℂ V)
    (cX : Module.Basis (Fin LX) ℂ VX)
    (cZ : Module.Basis (Fin LZ) ℂ VZ)
    (Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T))
    (VXt : Submodule ℂ V) (VW : Submodule ℂ (VX × (Fin m → VZ))) :
    IsWeightTwoSpecializationBijective z σ₀ hz cV cX cZ Ψ VXt VW ↔
    let rel := fun x y : T => x = z ∧ y = 0
    let Λ := RingQuot rel
    let ev₀ := RingQuot.mkAlgHom ℂ rel
    let descend (s : T →ₐ[ℂ] T) (hs : s z = z) : Λ →ₐ[ℂ] Λ :=
      RingQuot.liftAlgHom ℂ ⟨ev₀.comp s, by
        rintro x y ⟨hx, hy⟩
        change ev₀ (s x) = ev₀ (s y)
        rw [hx, hy, hs, map_zero]
        exact RingQuot.mkAlgHom_rel ℂ (show rel z 0 from ⟨rfl, rfl⟩)⟩
    let restrictBulk := descend σ₀ hz
    let ΛA := restrictBulk.range
    let W := VX × (Fin m → VZ)
    let bW : Module.Basis (Fin LX ⊕ ((_ : Fin m) × Fin LZ)) ℂ W :=
      cX.prod (Pi.basis fun _ : Fin m => cZ)
    let eCod : ((VX ⊗[ℂ] T) × (Fin m → (VZ ⊗[ℂ] T))) ≃ₗ[ℂ] (T ⊗[ℂ] W) :=
      ((LinearEquiv.prodCongr (TensorProduct.comm ℂ VX T)
          (LinearEquiv.piCongrRight fun _ => TensorProduct.comm ℂ VZ T)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
          (TensorProduct.piRight ℂ ℂ T (fun _ : Fin m => VZ)).symm)).trans
        (TensorProduct.prodRight ℂ ℂ T VX (Fin m → VZ)).symm
    let ΨC : T ⊗[ℂ] V ≃ₗ[ℂ] T ⊗[ℂ] W :=
      ((TensorProduct.comm ℂ T V).trans Ψ).trans eCod
    ∀ (Ψ₀ : Λ ⊗[ℂ] V →ₗ[Λ] Λ ⊗[ℂ] W)
      (_hΨ₀ : ∀ i j,
        (bW.baseChange Λ).repr (Ψ₀ (cV.baseChange Λ j)) i =
          ev₀ ((bW.baseChange T).repr (ΨC (cV.baseChange T j)) i))
      (P : ΛA ⊗[ℂ] V →ₗ[ΛA] ΛA ⊗[ℂ] W)
      (_hP : ∀ i j,
        (bW.baseChange ΛA).repr (P (cV.baseChange ΛA j)) i =
          restrictBulk.rangeRestrict ((bW.baseChange Λ).repr (Ψ₀ (cV.baseChange Λ j)) i)),
      Set.BijOn P (VXt.baseChange ΛA : Set (ΛA ⊗[ℂ] V))
        (VW.baseChange ΛA : Set (ΛA ⊗[ℂ] W)) := by
  rfl

end HodgeAtoms
