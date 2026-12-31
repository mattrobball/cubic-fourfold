module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection

public section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The pairing `evaluateSheafDualSection R M W s x` of a section `s` of `M` over `W` with a
section `x` of the internal dual of `M` over `W` is the value at `s` of the morphism
`M.over W ⟶ unit.over W` attached to `x` by `SheafOfModules.ihomObjEquiv`. -/
theorem evaluateSheafDualSection_eq {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} (M : SheafOfModules.{w} (ringCatSheaf R)) (W : C)
    (s : M.val.obj (op W)) (x : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection R M W s x =
      (M.ihomObjEquiv (𝟙_ _) W x).val.app (op (Over.mk (𝟙 W))) s := by
  rw [evaluateSheafDualSection]
  exact SheafOfModules.ihom_ev_app_tmul (M := M) (N := 𝟙_ (SheafOfModules (ringCatSheaf R))) W s x

end HodgeAtoms.Stack
