module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.atlas_ident_bank
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.atlas_ident_extend

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If the two-fibre product `S ×_W U` has discrete fibres over the big site (it is the functor
`V`), then an object over a scheme `D` of `B`, pulled back along any morphism `M ⟶ D`, has no
automorphism other than the identity. -/
@[blueprint "atlas_ident_rigid"]
theorem atlasIdent_rigid
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
    (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T)
    (hF : ∀ T, (F T).IsEquivalence)
    {D : Scheme.{u}} (hD : B.Contains D)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D⟩)
    {M : Scheme.{u}} (m : M ⟶ D)
    (φ : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left m.op).obj y ⟶
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left m.op).obj y) :
    φ = 𝟙 _ := by
  have hBank : ∀ {D' : Scheme.{u}} (hD' : B.Contains D')
      (y' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D'⟩)
      (φ' : y' ⟶ y'), φ' = 𝟙 y' := fun {D'} hD' y' φ' =>
    atlasIdent_bank K X W U bU B hS h𝒳 S hSAlg hAS νproj V pHom F hF hD' y' φ'
  exact atlasIdent_extend K X W U bU B hS h𝒳 S hSAlg hAS νproj V pHom F hF hBank hD y m φ

end HodgeAtoms.Stack.IntegralSubstack
