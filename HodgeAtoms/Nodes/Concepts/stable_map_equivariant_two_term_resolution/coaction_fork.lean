module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer

public noncomputable section

open CategoryTheory TauCeti.Comodule
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- For a right comodule V over a coalgebra H, the coaction presents V as a split equalizer of the two maps on V tensor H induced by coaction and comultiplication. In particular the equalizer is preserved by arbitrary functors. -/
theorem comoduleCoactionSplitEqualizer
    {K H V : Type} [Field K] [AddCommGroup H] [Module K H] [Coalgebra K H]
    [AddCommGroup V] [Module K V] [TauCeti.Comodule K H V] :
    let ρ := coact (R := K) (C := H) (M := V)
    let Δ := Coalgebra.comul (R := K) (A := H)
    Nonempty (IsSplitEqualizer (ModuleCat.ofHom (ρ.rTensor H))
      (ModuleCat.ofHom ((TensorProduct.assoc K V H H).symm.toLinearMap ∘ₗ Δ.lTensor V))
      (ModuleCat.ofHom ρ)) := by
  intro ρ Δ
  let ε := Coalgebra.counit (R := K) (A := H)
  let r := (TensorProduct.rid K V).toLinearMap ∘ₗ ε.lTensor V
  let t := (TensorProduct.rid K (V ⊗[K] H)).toLinearMap ∘ₗ ε.lTensor (V ⊗[K] H)
  refine ⟨⟨ModuleCat.ofHom r, ModuleCat.ofHom t, ?_, ?_, ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext
    exact LinearMap.ext fun v => (coassoc_symm_apply (R := K) (C := H) v).symm
  · apply ModuleCat.hom_ext
    exact LinearMap.ext fun v => rid_lTensor_counit_coact (R := K) (C := H) v
  · apply ModuleCat.hom_ext
    change t ∘ₗ ((TensorProduct.assoc K V H H).symm.toLinearMap ∘ₗ Δ.lTensor V) = LinearMap.id
    have ht (v : V) (z : H ⊗[K] H) :
        t ((TensorProduct.assoc K V H H).symm (v ⊗ₜ[K] z)) =
          v ⊗ₜ[K] (TensorProduct.rid K H (ε.lTensor H z)) := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul x y => simp [t]
    ext v x
    change t ((TensorProduct.assoc K V H H).symm (v ⊗ₜ[K] Δ x)) = v ⊗ₜ[K] x
    rw [ht]
    simp [ε, Δ, Coalgebra.lTensor_counit_comul]
  · apply ModuleCat.hom_ext
    change t ∘ₗ ρ.rTensor H = ρ ∘ₗ r
    ext v x
    simp [t, r]

end HodgeAtoms
