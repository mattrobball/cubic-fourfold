module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

@[expose] public section

open CategoryTheory Opposite

universe w v u

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

@[blueprint "fixed_source_lifting_obstruction.sheaf_pseudo_torsor"]
structure PseudoTorsor (G : Sheaf J GrpCat.{w}) where
  /-- The underlying sheaf of sets. -/
  sheaf : Sheaf J (Type w)
  /-- The action of sections of `G` on sections of the pseudo-torsor. -/
  [mulAction (U : Cᵒᵖ) : MulAction (G.obj.obj U) (sheaf.obj.obj U)]
  /-- Restriction compatibility of the sectionwise actions. -/
  map_smul (U V : Cᵒᵖ) (f : U ⟶ V) (g : G.obj.obj U) (p : sheaf.obj.obj U) :
    sheaf.obj.map f (g • p) = G.obj.map f g • sheaf.obj.map f p
  /-- Simple transitivity of the sectionwise actions. -/
  bijective_action (U : Cᵒᵖ) :
    Function.Bijective fun x : G.obj.obj U × sheaf.obj.obj U ↦ (x.1 • x.2, x.2)

attribute [instance] PseudoTorsor.mulAction


end HodgeAtoms
