module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Sites.Pretopology

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The fibre of a stack in groupoids over a scheme with no points is contractible: any two
objects are isomorphic, and between any two objects there is at most one morphism. -/
theorem empty_fiber_iso_and_subsingleton (X : StackInGroupoids.{u})
    {E : Scheme.{u}} (hE : IsEmpty E)
    (a b : X.toSchPseudofunctor.obj (.mk (op E))) :
    Nonempty (a ≅ b) ∧ Subsingleton (a ⟶ b) := by
  have hbot : (⊥ : Sieve E) ∈ Scheme.fppfTopology E :=
    Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage E
      (Scheme.bot_mem_grothendieckTopology E)
  let emp : PEmpty.{u + 1} → Scheme.{u} := PEmpty.elim
  let f : ∀ i : PEmpty.{u + 1}, emp i ⟶ E := fun i => PEmpty.elim i
  have hsieve : Sieve.ofArrows emp f = ⊥ := by
    ext S g
    simp only [Sieve.ofArrows, Sieve.bot_apply, iff_false]
    rintro ⟨_, _, _, ⟨i⟩, _⟩
    exact PEmpty.elim i
  have hEq : (X.toSchPseudofunctor.toDescentData f).IsEquivalence :=
    X.toSchPseudofunctor.isEquivalence_toDescentData f (hsieve ▸ hbot)
  have hD_iso : (X.toSchPseudofunctor.toDescentData f).obj a ≅
      (X.toSchPseudofunctor.toDescentData f).obj b :=
    { hom := { hom := fun i => PEmpty.elim i, comm := fun _ _ i₁ => PEmpty.elim i₁ }
      inv := { hom := fun i => PEmpty.elim i, comm := fun _ _ i₁ => PEmpty.elim i₁ }
      hom_inv_id := by ext i; exact PEmpty.elim i
      inv_hom_id := by ext i; exact PEmpty.elim i }
  have hff := (X.toSchPseudofunctor.toDescentData f).asEquivalence.fullyFaithfulFunctor
  refine ⟨⟨hff.preimageIso hD_iso⟩, ⟨fun φ ψ => hff.map_injective (by ext i; exact PEmpty.elim i)⟩⟩

/-- For a stack in groupoids over schemes, the fibre category over the empty scheme is contractible:
any two objects are isomorphic, and each hom set is a subsingleton. -/
@[blueprint "stack_empty_fibre_contractible"]
theorem emptyFibre_contractible (X : StackInGroupoids.{u}) :
    ∀ (a b : X.toSchPseudofunctor.obj ⟨op Scheme.empty⟩),
      Nonempty (a ≅ b) ∧ Subsingleton (a ⟶ b) := fun a b =>
  empty_fiber_iso_and_subsingleton X (inferInstanceAs (IsEmpty ↥(∅ : Scheme.{u}))) a b

end HodgeAtoms.Stack
