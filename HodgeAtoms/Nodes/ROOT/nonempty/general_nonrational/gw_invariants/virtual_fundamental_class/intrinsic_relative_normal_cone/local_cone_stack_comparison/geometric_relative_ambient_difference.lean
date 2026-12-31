module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_difference_models
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_on_affine_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_cells_agree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_cover

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
local notation "PB" f:arg => Scheme.Modules.pullback f

set_option backward.isDefEq.respectTransparency false in
/-- Compatible affine lifts jointly cover the source of the closed immersion, and the
candidate difference agrees with the diagonal construction on every compatible chart. -/
@[blueprint "geometric_relative_ambient_difference"]
def IsGeometricRelativeAmbientDifference
    {S : StackInGroupoids.{u}} {U P U' P' : Scheme.{u}}
    {p : SS P ⟶ S.toSchPseudofunctor} {p' : SS P' ⟶ S.toSchPseudofunctor}
    (i : U ⟶ P) (i' : U' ⟶ P') [IsClosedImmersion i']
    (h : U' ⟶ U) (Ω : P.Modules)
    (eChart : RelativeAmbientCotangentCharts p Ω)
    (q₀ q₁ : P' ⟶ P)
    (cell₀ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₀).vcomp p) ≅ p')
    (cell₁ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₁).vcomp p) ≅ p')
    (Δ : (PB h).obj ((PB i).obj Ω) ⟶ i'.conormal.obj) : Prop :=
  i' ≫ q₀ = h ≫ i ∧ i' ≫ q₁ = h ≫ i ∧
  RelativeAmbientCellsAgree i' q₀ q₁ cell₀ cell₁ ∧
  (∃ a : SmoothAtlas S.toSchPseudofunctor,
    HasRelativeAmbientAtlasCover a i i' h q₀ q₁ cell₀ cell₁) ∧
  ∀ (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (W W' : Scheme.{u}) [IsAffine W] [IsAffine W']
    (x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v))
    (x' : StackInGroupoids.Hom (schemeStack W') (twoFibreProductStack p' v))
    (ex : IsRepresentableWith (HoldsViaSome @Etale) x)
    (_ : IsRepresentableWith (HoldsViaSome @Etale) x')
    (r : W ⟶ P) (s : W ⟶ V)
    (er : x ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v ≅ schemeStackMap r)
    (es : x ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v ≅ schemeStackMap s)
    (r' : W' ⟶ P')
    (_ : x' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' v ≅ schemeStackMap r')
    (f₀ f₁ : W' ⟶ W)
    (_ : IsRelativeAmbientAtlasLift p p' v x x' q₀ f₀ cell₀)
    (_ : IsRelativeAmbientAtlasLift p p' v x x' q₁ f₁ cell₁),
    let j := pullback.fst r' i'
    let g := pullback.snd r' i'
    let cart : IsPullback j g r' i' := IsPullback.of_hasPullback r' i'
    ∀ (hs : f₀ ≫ (s ≫ eV.hom) = f₁ ≫ (s ≫ eV.hom))
      (hf : j ≫ f₀ = j ≫ f₁),
      ∃ comm : (g ≫ h) ≫ i = (j ≫ f₀) ≫ r,
      IsRegularClosedImmersion (pullback.diagonal (s ≫ eV.hom)) ∧
      IsRelativeDifferenceOnAffineChart h r cart R (s ≫ eV.hom) f₀ f₁ hs hf comm Ω
        (eChart.isoAt R V eV v hv W x ex r s er es) Δ

end HodgeAtoms.Stack
