module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization

/-!
# Quasi-coherent pullback on the small étale site of an algebraic space

The quasi-coherent pullback `g^* N` of a quasi-coherent `O_Z`-module `N` along a morphism
`g : X ⟶ Z` of algebraic spaces, as a sheaf of `O_X`-modules on the small étale site of `X`
with the scheme-object étale site and stored charts.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The quasi-coherent pullback `g^* N` on the small étale site of `X`.

For an algebraic space `X`, a scheme `Z`, a morphism `g : X ⟶ Z` of algebraic spaces and a
quasi-coherent `O_Z`-module `N`, this is the sheaf of `O_X`-modules on the scheme-object étale
site of `X` whose value at a stored chart `U ⟶ X ⟶ Z` is the global sections of the usual
pullback `(g ∘ u)^* N` along the chart, with restriction along site arrows induced by the chart
morphisms and the canonical pullback-composition isomorphisms; its underlying presheaf is the
chart-realization presheaf, it is a sheaf by étale descent, its universe-lifted realization is
quasi-coherent by the local chart model, and its restriction to a scheme chart is the étale
sheaf of the scheme pullback. The accompanying notions on the ringed étale site are the
quasi-coherence predicate `SheafOfModules.isQuasicoherent`, the internal Hom and tensor
structure `TauCeti.SheafOfModules.monoidalClosed`, and finite locally free modules
`SheafOfModules.isFiniteLocallyFree` with the dual-tensor-Hom isomorphism for finite locally
free `E`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.quasi_coherent_pullback"]
def quasiCoherentPullback (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :=
  etaleModuleRealization X Z g N hN


end HodgeAtoms.Stack
