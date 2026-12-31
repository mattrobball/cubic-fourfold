module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_relative_diagonal_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" f:arg => Scheme.Modules.pullback f
local notation "PBComp" f:arg g:arg => Scheme.Modules.pullbackComp f g

set_option backward.isDefEq.respectTransparency false in
/-- A global difference restricts to the pullback of the diagonal conormal on an affine chart. -/
@[blueprint "relative_difference_on_affine_chart"]
def IsRelativeDifferenceOnAffineChart
    {P U U' P' W W' Z : Scheme.{u}} [IsAffine W] [IsAffine W']
    {i : U ⟶ P} {i' : U' ⟶ P'} [IsClosedImmersion i']
    (h : U' ⟶ U) (r : W ⟶ P) {r' : W' ⟶ P'}
    {j : Z ⟶ W'} {g : Z ⟶ U'} [IsClosedImmersion j] (cart : IsPullback j g r' i')
    (R : CommRingCat.{u}) (s : W ⟶ Spec R)
    (f₀ f₁ : W' ⟶ W) (hs : f₀ ≫ s = f₁ ≫ s) (hf : j ≫ f₀ = j ≫ f₁)
    (comm : (g ≫ h) ≫ i = (j ≫ f₀) ≫ r)
    (Ω : P.Modules)
    (e : letI : W.Over (Spec R) := ⟨s⟩
         (PB r).obj Ω ≅ W.relativeDifferentials R)
    (Δ : (PB h).obj ((PB i).obj Ω) ⟶ i'.conormal.obj) : Prop :=
  let Δlocal := (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose
  (PB g).map Δ ≫ conormalCartesianMap cart =
    (PBComp g h).hom.app ((PB i).obj Ω) ≫
      (PBComp (g ≫ h) i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr comm).hom.app Ω ≫
      (PBComp (j ≫ f₀) r).inv.app Ω ≫
      (PBComp j f₀).inv.app ((PB r).obj Ω) ≫
      (PB j).map ((PB f₀).map e.hom) ≫ Δlocal

end HodgeAtoms.Stack
