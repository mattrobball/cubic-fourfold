module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# A frame coordinate controlling generation on refinements

Step 2 of assessment #532 for `dense_open_of_nonzero_rational_section`. On any ringed site, a
slice frame `e : R|_W ≅ M|_W` and a nonzero section `y` of `M` over `W` give a nonzero scalar
`c` over `W` (the frame coordinate of `y`) such that over every arrow `k : T ⟶ W` along which
`c` restricts to a unit, every section of `M` over `T` is uniquely a scalar multiple of the
restriction of `y`.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v₁ u₁

/-- Let `R` be a sheaf of rings on a site `C`, `M` a sheaf of `R`-modules, `W` an object of `C`,
`e : R|_W ≅ M|_W` an isomorphism of sheaves of `R|_W`-modules on the slice over `W`, and `y` a
nonzero section of `M` over `W`. Then there is a nonzero `c ∈ R(W)` such that for every arrow
`k : T ⟶ W` with `R(k)(c)` a unit of `R(T)`, every section `m` of `M` over `T` is `r • M(k)(y)`
for exactly one `r ∈ R(T)`. -/
@[blueprint "dense_open_frame_scalar"]
theorem exists_frameScalar_existsUnique_smul {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} (M : SheafOfModules.{u} R) (W : C)
    (e : SheafOfModules.unit (R.over W) ≅ M.over W)
    (y : M.val.obj (op W)) (hy : y ≠ 0) :
    ∃ c : R.obj.obj (op W), c ≠ 0 ∧ ∀ {T : C} (k : T ⟶ W),
      IsUnit ((R.obj.map k.op).hom c) →
        ∀ m : M.val.obj (op T), ∃! r : R.obj.obj (op T),
          r • (show M.val.obj (op T) from (M.val.map k.op).hom y) = m := by
  classical
  -- The frame coordinate at an arrow `k : T ⟶ W`, as a linear equivalence.
  let ev : ∀ {T : C} (k : T ⟶ W), (M.over W).val.obj (op (Over.mk k)) ≃ₗ[
      (R.over W).obj.obj (op (Over.mk k))] (R.over W).obj.obj (op (Over.mk k)) :=
    fun k => ((SheafOfModules.evaluation _ (op (Over.mk k))).mapIso e.symm).toLinearEquiv
  let c : R.obj.obj (op W) :=
    ev (𝟙 W) (show (M.over W).val.obj (op (Over.mk (𝟙 W))) from y)
  -- The coordinate of the restriction of `y` along `k` is the restriction of `c`.
  have hnat : ∀ {T : C} (k : T ⟶ W),
      ev k (show (M.over W).val.obj (op (Over.mk k)) from (M.val.map k.op).hom y) =
        (show (R.over W).obj.obj (op (Over.mk k)) from (R.obj.map k.op).hom c) := by
    intro T k
    let i : Over.mk k ⟶ Over.mk (𝟙 W) := Over.homMk k (Category.comp_id k)
    have h := ConcreteCategory.congr_hom (e.inv.val.naturality i.op)
      (show (M.over W).val.obj (op (Over.mk (𝟙 W))) from y)
    exact h
  refine ⟨c, ?_, ?_⟩
  · intro hc
    apply hy
    have h0 : ev (𝟙 W) (show (M.over W).val.obj (op (Over.mk (𝟙 W))) from y) =
        ev (𝟙 W) 0 := by
      rw [map_zero]
      exact hc
    exact (ev (𝟙 W)).injective h0
  · intro T k hk m
    have hu : IsUnit (ev k
        (show (M.over W).val.obj (op (Over.mk k)) from (M.val.map k.op).hom y)) := by
      rw [hnat k]
      exact hk
    have hb := LinearEquiv.bijective_smul_of_isUnit_apply (ev k) hu
    exact (Function.bijective_iff_existsUnique _).1 hb m

end HodgeAtoms.Stack
