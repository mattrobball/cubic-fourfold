module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api

public section

open CategoryTheory

namespace HodgeAtoms

/-- Borel restriction is contravariantly functorial in the equivariant map. -/
@[blueprint "HodgeAtoms.borelRestriction_comp"]
theorem borelRestriction_comp {R : Type u} [CommRing R] (M : ModuleCat.{u} R) {Y Y' Y'' : Type u}
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    [TopologicalSpace Y''] [MulAction ℂˣ Y''] [ContinuousSMul ℂˣ Y'']
    (f : C(Y', Y'')) (hf : ∀ (t : ℂˣ) (y : Y'), f (t • y) = t • f y)
    (g : C(Y, Y')) (hg : ∀ (t : ℂˣ) (y : Y), g (t • y) = t • g y) (k : ℕ) :
    borelRestriction M (f.comp g) (fun t y => by simp [hg, hf]) k =
      borelRestriction M f hf k ≫ borelRestriction M g hg k := by
  have h : borelApproximationMap (f.comp g) (fun t y => by simp [hg, hf]) k =
      borelApproximationMap g hg k ≫ borelApproximationMap f hf k := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change borelApproximationMap (f.comp g) _ k (TauCeti.BalancedProduct.mk ℂˣ e y) =
      borelApproximationMap f hf k (borelApproximationMap g hg k
        (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [borelApproximationMap_mk, borelApproximationMap_mk, borelApproximationMap_mk]
    rfl
  rw [borelRestriction, borelRestriction, borelRestriction, h, op_comp, Functor.map_comp]
  rfl

/-- Borel restriction is singular cohomology pullback on the finite model. -/
theorem borelRestriction_eq_singularCohomologyMap {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) {Y Y' : Type u}
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (k : ℕ) :
    borelRestriction M f hf k =
      TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (borelApproximationMap f hf k) k := by
  rw [borelRestriction, TauCeti.singularCohomologyFunctor_map]
  rfl

end HodgeAtoms
