module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
local notation "PB" f:arg => Scheme.Modules.pullback f

/-- Relative cotangent identifications on the affine étale charts of a smooth base change. -/
structure RelativeAmbientCotangentCharts {S : StackInGroupoids.{u}} {P : Scheme.{u}}
    (p : SS P ⟶ S.toSchPseudofunctor) (Ω : P.Modules) where
  /-- The cotangent identification on the specified affine étale chart. -/
  isoAt (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (W : Scheme.{u}) [IsAffine W]
    (x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v))
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (r : W ⟶ P) (s : W ⟶ V)
    (er : x ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v ≅ schemeStackMap r)
    (es : x ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v ≅ schemeStackMap s) :
    letI : W.Over (Spec R) := ⟨s ≫ eV.hom⟩
    (PB r).obj Ω ≅ W.relativeDifferentials R


end HodgeAtoms.Stack
