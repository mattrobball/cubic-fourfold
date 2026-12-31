module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap

public section

namespace HodgeAtoms

open CategoryTheory

/-- On a class `[v, y]`, the induced finite Borel map sends it to `[v, f y]`. -/
theorem borelApproximationMap_mk {Y Y' : Type u} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (k : ℕ)
    (e : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) (y : Y) :
    borelApproximationMap f hf k (TauCeti.BalancedProduct.mk ℂˣ e y) =
      TauCeti.BalancedProduct.mk ℂˣ e (f y) := by
  exact TauCeti.BalancedProduct.mapRight_mk f hf e y

/-- The Borel approximation map is the `TopCat` morphism associated to balanced-product
`mapRight`. -/
theorem borelApproximationMap_eq_ofHom_mapRight {Y Y' : Type u} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [TopologicalSpace Y'] [MulAction ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (k : ℕ) :
    borelApproximationMap f hf k =
      TopCat.ofHom
        { toFun := TauCeti.BalancedProduct.mapRight
            (E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) f hf
          continuous_toFun := TauCeti.BalancedProduct.continuous_mapRight f hf f.continuous } := by
  rfl

/-- The Borel projection `E_k ×_T Y → E_k ×_T pt` composed with the section map of a
fixed point `w : Y` is the identity on `E_k ×_T pt`, so it induces the identity map on
integral singular homology. -/
theorem borelApproximationMap_const_comp_singularHomology_map_id
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] (w : Y) (k n : ℕ)
    (hfsec : ∀ (t : ℂˣ) (p : PUnit.{1}),
      ContinuousMap.const PUnit.{1} w (t • p) =
        t • ContinuousMap.const PUnit.{1} w p)
    (hfproj : ∀ (t : ℂˣ) (y : Y),
      ContinuousMap.const Y PUnit.unit (t • y) =
        t • ContinuousMap.const Y PUnit.unit y) :
    (borelApproximationMap (ContinuousMap.const PUnit.{1} w) hfsec k ≫
        borelApproximationMap (ContinuousMap.const Y PUnit.unit) hfproj k =
      𝟙 (borelApproximation PUnit.{1} k)) ∧
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map
        (borelApproximationMap (ContinuousMap.const PUnit.{1} w) hfsec k ≫
          borelApproximationMap (ContinuousMap.const Y PUnit.unit) hfproj k) =
      𝟙 _) := by
  have hcomp :
      borelApproximationMap (ContinuousMap.const PUnit.{1} w) hfsec k ≫
          borelApproximationMap (ContinuousMap.const Y PUnit.unit) hfproj k =
        𝟙 (borelApproximation PUnit.{1} k) := by
    ext x
    induction x using TauCeti.BalancedProduct.ind with
    | h e p =>
      show borelApproximationMap (ContinuousMap.const Y PUnit.unit) hfproj k
          (borelApproximationMap (ContinuousMap.const PUnit.{1} w) hfsec k
            (TauCeti.BalancedProduct.mk ℂˣ e p)) =
        TauCeti.BalancedProduct.mk ℂˣ e p
      rw [borelApproximationMap_mk, borelApproximationMap_mk]
  refine ⟨hcomp, ?_⟩
  rw [hcomp]
  exact CategoryTheory.Functor.map_id _ _

end HodgeAtoms
