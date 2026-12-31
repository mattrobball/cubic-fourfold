module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_lifted_presentation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Suppose the big fppf site `B` contains the scheme of some smooth atlas `A'` of the stack `𝒳`
and an étale presentation of an algebraic space representing `A' ×_𝒳 A'` (`hA`). Let `A` be a
smooth atlas of `𝒳` with `A.U` in `B`, `V` a scheme of `B` and `t : h_V ⟶ 𝒳`. Then every
algebraic space representing `A.U ×_𝒳 V` has an étale presentation by a scheme of `B`. -/
@[blueprint "def.stack_layer.stacks_bridge.atlas_point_space_presentation"]
theorem exists_etalePresentation_contains_atlasPoint (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}}
    (𝒳 : StackOver S)
    (hA : ∃ (A' : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R' : SpaceRep A'.map A'.map)
      (π' : EtalePresentation R'.space), B.Contains A'.U ∧ B.Contains π'.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    {V : Scheme.{u}} (hV : B.Contains V)
    (t : (schemeStack V).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map t) :
    ∃ π : EtalePresentation R.space, B.Contains π.U := by
  obtain ⟨A', R', π', -, hπ'⟩ := hA
  obtain ⟨W', e₁, s₁, hW', he₁, he₁', φ₁⟩ := exists_etale_local_lift_atlas B A' hAU A.map
  obtain ⟨V', e₂, s₂, hV', he₂, he₂', φ₂⟩ := exists_etale_local_lift_atlas B A' hV t
  exact exists_etalePresentation_of_atlas_lifts B A' R' π' hπ' A.map t R hW' hV'
    e₁ he₁ he₁' s₁ φ₁ e₂ he₂ he₂' s₂ φ₂


end HodgeAtoms.Stack.StacksBridge
