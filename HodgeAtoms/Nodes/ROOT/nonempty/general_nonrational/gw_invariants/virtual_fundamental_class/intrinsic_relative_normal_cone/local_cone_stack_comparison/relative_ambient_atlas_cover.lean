module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Compatible affine étale lifts along the given smooth atlas cover the closed source. -/
@[blueprint "relative_ambient_atlas_cover"]
structure HasRelativeAmbientAtlasCover
    {S : StackInGroupoids.{u}} {U P U' P' : Scheme.{u}}
    {p : SS P ⟶ S.toSchPseudofunctor} {p' : SS P' ⟶ S.toSchPseudofunctor}
    (a : SmoothAtlas S.toSchPseudofunctor) (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U)
    (q₀ q₁ : P' ⟶ P)
    (cell₀ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₀).vcomp p) ≅ p')
    (cell₁ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₁).vcomp p) ≅ p') : Prop where
  /-- A compatible affine étale chart above each point of the closed source. -/
  exists_chart :
    ∀ z : U',
      ∃ (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
        (k : V ⟶ a.U) (_ : IsOpenImmersion k)
        (v : StackInGroupoids.Hom (schemeStack V) S)
        (_ : (show SS V ⟶ S.toSchPseudofunctor from v) ≅ (schemeStackMap k).vcomp a.map)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
        (W W' : Scheme.{u}) (_ : IsAffine W) (_ : IsAffine W')
        (x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v))
        (x' : StackInGroupoids.Hom (schemeStack W') (twoFibreProductStack p' v))
        (_ : IsRepresentableWith (HoldsViaSome @Etale) x)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) x')
        (r : W ⟶ P) (s : W ⟶ V)
        (_ : x ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v ≅ schemeStackMap r)
        (_ : x ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v ≅ schemeStackMap s)
        (r' : W' ⟶ P')
        (_ : x' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' v ≅ schemeStackMap r')
        (f₀ f₁ : W' ⟶ W),
        let j := pullback.fst r' i'
        let g := pullback.snd r' i'
        IsRelativeAmbientAtlasLift p p' v x x' q₀ f₀ cell₀ ∧
        IsRelativeAmbientAtlasLift p p' v x x' q₁ f₁ cell₁ ∧
        f₀ ≫ (s ≫ eV.hom) = f₁ ≫ (s ≫ eV.hom) ∧ j ≫ f₀ = j ≫ f₁ ∧
        (g ≫ h) ≫ i = (j ≫ f₀) ≫ r ∧ z ∈ Set.range g

end HodgeAtoms.Stack
