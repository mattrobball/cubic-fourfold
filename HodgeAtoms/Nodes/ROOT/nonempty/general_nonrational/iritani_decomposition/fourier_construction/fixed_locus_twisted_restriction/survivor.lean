module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_component_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_survivor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_invertible
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X


variable {Q B : StackInGroupoids.{0}} {n : ℕ}

/-- A surviving marking retains both its ordinary line and the action of the inverse loop. -/
def BigJFixedSurvivor (x : St[Q] ⟶ St[B]) (v : x ≅ x)
    (b : St[B] ⟶ markedCurveStack n) (i : Fin n) (E : StackFiniteLocallyFreeModule Q)
    (r : ∀ R : CommRingCat.{0}, St[Q].obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤)) : Prop :=
    ∃ (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩),
      IsPrestableMarkedCotangentRepresentation i hG hS L ∧
      Nonempty (E.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q) (x ≫ b) L).carrier) ∧
      ∀ R u, BigJFixedLoopScalar x v b L (Spec R) u (r R u)

theorem BigJFixedSurvivor_iff (x : St[Q] ⟶ St[B]) (v : x ≅ x)
    (b : St[B] ⟶ markedCurveStack n) (i : Fin n) (E : StackFiniteLocallyFreeModule Q)
    (r : ∀ R : CommRingCat.{0}, St[Q].obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤)) :
    BigJFixedSurvivor x v b i E r ↔
    ∃ (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩),
      IsPrestableMarkedCotangentRepresentation i hG hS L ∧
      Nonempty (E.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q) (x ≫ b) L).carrier) ∧
      ∀ R u, BigJFixedLoopScalar x v b L (Spec R) u (r R u) := Iff.rfl

end HodgeAtoms.Stack
