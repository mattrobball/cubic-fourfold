module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack

/-!
# The morphism of coarse spaces induced by a morphism of stacks

New-layer restatement (stacks over any base scheme `B`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old `induced_coarse_morphism` (stated there over `Spec ℂ`; nothing in
it uses the complex numbers).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a Deligne–Mumford stack, separated and of finite type over `B`, with a coarse moduli
map `π : X ⟶ M` to an algebraic space `M`, and let `Y` be any pseudofunctor on schemes with a
morphism `ρ : Y ⟶ N` to an algebraic space `N`. For every morphism `q : X ⟶ Y` there is a unique
morphism `f : M ⟶ N` such that `π` followed by `f` and `q` followed by `ρ` are related by a
modification. In particular this applies when `ρ` is a coarse moduli map of `Y`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.induced_coarse_morphism"]
theorem inducedCoarseMorphism {B : Scheme.{u}} (X : StackOver B) (Y : SchPseudofunctor.{u})
    (hX : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (M N : AlgSpace.{u})
    (π : StackInGroupoids.Hom X.X (ofAlgSpace M))
    (ρ : Y.StrongTrans (ofAlgSpace N).toSchPseudofunctor)
    (hπ : coarseModuliSpaceDMStack X hX hSep hFT M π)
    (q : X.X.toSchPseudofunctor.StrongTrans Y) :
    ∃! f : M ⟶ N, Nonempty (Pseudofunctor.StrongTrans.Modification
      (π.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) (q.vcomp ρ)) := by
  rcases hπ.1 N (q.vcomp ρ) with ⟨f, hcommutes, hunique⟩
  exact ⟨f, hcommutes, fun g hg => hunique g hg⟩

end HodgeAtoms.Stack
