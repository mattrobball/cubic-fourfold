module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
variable {A : Type} [CommRing A] [Algebra ℚ A]

local notation "Hloc(" M ")" =>
  DirectSum ℕ (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))

variable (r : ℕ) (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Index of the normalized lifts of a trivial split-torus action: a descent of the
identity cocone, a natural Chow degree and an ordinary rational Chow class. -/
@[blueprint "localized_trivial_action_betti_index"]
abbrev LocalizedTrivialActionBettiIndex : Type _ :=
  { q : (stackActionQuotientSlicePresentation Tgrp G
      ((trivialCoherentAction (yonedaGrp.obj Tgrp) G.val).restrictGroup (yonedaGrp.map (𝟙 Tgrp)))).1 ⟶
        G.val // IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
        (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) q } ×
    (Σ d : ℕ, rationalChowGroup (Base(G)).X (d : ℤ))

variable (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
variable {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
variable (hcoarse : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)

/-- The Betti value of a normalized lift: the ordinary rational Betti cycle class of the
Chow class, in twice its degree, with the coefficient one. -/
@[blueprint "localized_trivial_action_betti_value"]
def localizedTrivialActionBettiValue (p : LocalizedTrivialActionBettiIndex r G) : Hloc(M) :=
  DirectSum.of (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))
    (2 * p.2.1) ((1 : A) ⊗ₜ[ℚ] properDMStackBettiCycleClass hG hproper π hcoarse p.2.1 p.2.2)

/-- The Betti value is the ordinary Betti cycle class, in twice the degree, with coefficient one. -/
theorem localizedTrivialActionBettiValue_apply (p : LocalizedTrivialActionBettiIndex r G) :
    localizedTrivialActionBettiValue (A := A) r G hG hproper π hcoarse p =
      DirectSum.of (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))
        (2 * p.2.1) ((1 : A) ⊗ₜ[ℚ] properDMStackBettiCycleClass hG hproper π hcoarse p.2.1 p.2.2) := by
  rfl

end HodgeAtoms.Stack
