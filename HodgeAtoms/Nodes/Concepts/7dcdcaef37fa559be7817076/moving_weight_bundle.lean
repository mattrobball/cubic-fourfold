module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.RingTheory.Nagata

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonObj ZeroObject

namespace HodgeAtoms.Stack

universe u

/-- The zero finite locally free module on a stack. -/
def stackFiniteLocallyFree_zero (Z : StackInGroupoids.{u}) : StackFiniteLocallyFreeModule Z :=
  stackFiniteLocallyFree_ofTrans (fun _ => 0)
    (fun f => (FiniteLocallyFreeSheaf.pullback f.base).mapZeroObject)
    (fun _ => Iso.ext ((isZero_zero _).eq_of_tgt _ _))
    (fun _ _ => Iso.ext ((isZero_zero _).eq_of_tgt _ _))

/-- The bundle on an action quotient with the given weight pieces: the direct sum over a list of
characters `χ` of the pulled-back bundle of `χ` twisted by the line of character `-χ`. -/
@[blueprint "moving_weight_bundle"]
def movingWeightBundle {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X Z)
    (characters : List (Fin r →₀ ℤ))
    (bundle : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule Z) :
    StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X :=
  (characters.attach.map fun χ => stackFiniteLocallyFree_tensor
    (stackFiniteLocallyFree_pullback p (bundle χ))
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
          (-χ.val))))).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

end HodgeAtoms.Stack
