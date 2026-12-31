module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Unfolding equation for `cyclePushforward`. -/
theorem cyclePushforward_eq {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ) :
    cyclePushforward hX hY p hp k =
      Finsupp.linearCombination ℚ fun w =>
        let W := w.1
        let V := Classical.choose (reducedImageFactorization hX hY p hp W)
        let q := Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))
        let σ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))
        let D := compatibleDenseAffineOpens W V q σ.1 σ.2.2
        let A := Classical.choose D
        let B := Classical.choose (Classical.choose_spec D)
        let g : A ⟶ B := Classical.choose (Classical.choose_spec (Classical.choose_spec D))
        have hA : AlgebraicGeometry.IsIntegral A :=
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).1
        have hB : AlgebraicGeometry.IsIntegral B :=
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.1
        have hg : IsDominant g :=
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.2.1
        letI := hA
        letI := hB
        letI := hg
        if hd : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k then
          letI : Algebra B.functionField A.functionField :=
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
          Finsupp.single ⟨V, hd⟩
            ((Module.finrank B.functionField A.functionField : ℚ) *
              (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X W : ℚ))
        else 0 := by
  unfold cyclePushforward
  rfl

end HodgeAtoms.Stack
