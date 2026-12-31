module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- The conormal comparison of a Cartesian square depends on the square only through
its top and right maps: if two Cartesian squares of closed immersions have the same
left map, the same ambient immersion, and equal top and right maps, then their
comparisons agree up to the pullback congruence along the equality of the top maps. -/
theorem conormalCartesianMap_congr {U' P' W' Z : Scheme.{u}} {i' : U' ⟶ P'} [IsClosedImmersion i']
    {j : Z ⟶ W'} {g₁ g₂ : Z ⟶ U'} [IsClosedImmersion j] {r₁ r₂ : W' ⟶ P'}
    (sq₁ : IsPullback j g₁ r₁ i') (sq₂ : IsPullback j g₂ r₂ i') (hg : g₁ = g₂) (hr : r₁ = r₂) :
    (Scheme.Modules.pullbackCongr hg).hom.app i'.conormal.obj ≫
      Stack.conormalCartesianMap sq₂ =
        Stack.conormalCartesianMap sq₁ := by
  subst hg; subst hr
  simp only [Scheme.Modules.pullbackCongr]
  rfl

/-- Pullback congruences compose: the congruence along `f = f'` followed by the
congruence along `f' = f''` is the congruence along their composite. -/
theorem pullbackCongr_hom_app_trans {X Y : Scheme.{u}} {f f' f'' : X ⟶ Y}
    (h₁ : f = f') (h₂ : f' = f'') (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h₁).hom.app M ≫ (Scheme.Modules.pullbackCongr h₂).hom.app M =
      (Scheme.Modules.pullbackCongr (h₁.trans h₂)).hom.app M := by
  subst h₁; subst h₂; simp [Scheme.Modules.pullbackCongr]

end HodgeAtoms
