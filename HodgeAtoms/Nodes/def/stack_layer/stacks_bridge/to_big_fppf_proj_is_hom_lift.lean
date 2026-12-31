module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- A morphism of `ToBigFppfObj` lies over any morphism of the site that agrees with its base
morphism up to the identifications of the base objects. -/
@[blueprint "to_big_fppf_proj_is_hom_lift"]
theorem toBigFppfProj_isHomLift_of (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {𝒳 : StackOver S} {a b : StacksBridge.ToBigFppfObj B S hS 𝒳} (φ : a ⟶ b)
    {R R' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (f : R ⟶ R') (ha : a.base = R) (hb : b.base = R')
    (h : f = eqToHom ha.symm ≫ (show StacksBridge.ToBigFppfHom a b from φ).base ≫ eqToHom hb) :
    (StacksBridge.toBigFppfProj B S hS 𝒳).IsHomLift f φ :=
  IsHomLift.of_fac' _ f φ ((StacksBridge.toBigFppfProj_obj B S hS 𝒳 a).trans ha)
    ((StacksBridge.toBigFppfProj_obj B S hS 𝒳 b).trans hb)
    (by rw [h, StacksBridge.toBigFppfProj_map]; simp)

end HodgeAtoms.Stack.StacksBridge
