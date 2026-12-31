module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
import all HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.AlgebraicTopology.Singular.Contractible

public section

namespace HodgeAtoms

open CategoryTheory

/-- The composite of the fibre inclusion `Y → E_k ×_T Y` with the Borel projection
`E_k ×_T Y → E_k ×_T pt` is constant, so it induces the zero map on positive-degree
integral singular homology. -/
theorem borelFibreInclusion_proj_singularHomology_eq_zero
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] (k n : ℕ) (hn : n ≠ 0)
    (hf : ∀ (t : ℂˣ) (y : Y),
      ContinuousMap.const Y PUnit.unit (t • y) =
        t • ContinuousMap.const Y PUnit.unit y) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map
        (borelFibreInclusion Y k ≫
          borelApproximationMap (ContinuousMap.const Y PUnit.unit) hf k) = 0 := by
  have hcomp :
      borelFibreInclusion Y k ≫
          borelApproximationMap (ContinuousMap.const Y PUnit.unit) hf k =
        TopCat.ofHom (ContinuousMap.const Y
          (TauCeti.BalancedProduct.mk ℂˣ
            (E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
            ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩
            PUnit.unit)) := by
    ext y
    show borelApproximationMap (ContinuousMap.const Y PUnit.unit) hf k
        (TauCeti.BalancedProduct.mk ℂˣ
          (E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
          ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ y) =
      TauCeti.BalancedProduct.mk ℂˣ
        (E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
        ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩
        PUnit.unit
    rw [borelApproximationMap_mk]
  rw [hcomp]
  exact TauCeti.singularHomologyFunctor_map_const_eq_zero (ModuleCat.of ℤ ℤ) _ hn

/-- Naturality of the fibre inclusion: the fibre inclusion of `Y` followed by the
Borel map of an equivariant continuous map `f : Y ⟶ Y'` equals `f` followed by
the fibre inclusion of `Y'`. -/
theorem borelFibreInclusion_borelApproximationMap_comp {Y Y' : Type u} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [TopologicalSpace Y'] [MulAction ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (k : ℕ) :
    borelFibreInclusion Y k ≫ borelApproximationMap f hf k =
      TopCat.ofHom f ≫ borelFibreInclusion Y' k := by
  ext y
  show borelApproximationMap f hf k
      (TauCeti.BalancedProduct.mk ℂˣ
        (E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
        ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ y) =
    TauCeti.BalancedProduct.mk ℂˣ
      (E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
      ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ (f y)
  rw [borelApproximationMap_mk]

/-- The fibre inclusion `y ↦ [e₀, y]` sends `y` to the balanced-product class of
`(e₀, y)`, where `e₀ = (1, 0, …, 0)`. -/
theorem borelFibreInclusion_apply {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    (k : ℕ) (y : Y) :
    borelFibreInclusion Y k y =
      TauCeti.BalancedProduct.mk ℂˣ
        (E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
        ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ y := by
  show TauCeti.BalancedProduct.mk ℂˣ
      (E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
      ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ y =
    TauCeti.BalancedProduct.mk ℂˣ
      (E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
      ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ y
  rfl

end HodgeAtoms
