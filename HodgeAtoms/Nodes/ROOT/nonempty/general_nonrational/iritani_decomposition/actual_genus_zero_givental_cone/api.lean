module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.FormalLoop
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety) (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
  {L : ℕ} [NeZero L]
  (φ : Module.Basis (Fin L) ℂ (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j))
  (degree : Fin L → ℕ) (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
  (hcls : ∀ i, φ i =
    DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
  (unitIndex : Fin L) (hunit : degree unitIndex = 0)
  (hone : φ unitIndex = (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))

/-- Unfolding equation for the second component of `actualGenusZeroGiventalCone`: for a
coefficient ring `A'`, a filtration `F` with its completeness and cofinality proof, an algebra
map `f` from the graded Novikov ring and its continuity and grading proofs, the set of points is
the formal graph of the differential of the ordinary descendant potential, evaluated through
`f`. -/
theorem actualGenusZeroGiventalCone_snd_apply
    (A' : Type) [Ring A'] [Algebra ℂ A'] [_hA' : SupercommutativeRing A']
    [UniformSpace A'] [IsUniformAddGroup A'] [IsTopologicalRing A'] [T2Space A']
    (F : ℕ → Ideal A')
    (hTop : ((∀ w, IsComplete (SupercommutativeRing.grading (A := A') w : Set A')) ∧
      (∀ U ∈ nhds (0 : A'), ∃ n, (F n : Set A') ⊆ U)))
    (f : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA) →A[ℂ] A')
    (hCont : Continuous f)
    (hf : ∀ w r, (∀ d, r.val.coeff d ≠ 0 →
        novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) d = w) →
      f r ∈ SupercommutativeRing.grading (A := A') (w, 0)) :
    letI := smoothOfRelativeDimension_dim Y
    (actualGenusZeroGiventalCone Y A hA φ degree cls hcls unitIndex hunit hone).2
        A' F hTop f hCont hf =
      formalGermGraph degree unitIndex
        (ordinaryDualCoordinates (ordinaryPoincarePairing Y)
          (ordinaryPoincarePairing_nondegenerate Y) φ)
        (fun m => f (complexOrdinaryNovikovPotential Y
          (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
          (fun j => (ofLex j).1)
          (fun j => decide (degree (ofLex j).2 % 2 = 1))
          (TopologicalSpace.dim Y.over.left) A hA
          (fun j => degree (ofLex j).2)
          (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩)
          m)) := by
  rfl

/-- The second component of `actualGenusZeroGiventalCone` does not depend on the ideal
filtration or on the proof that it is cofinal, nor on the continuity and grading proofs of the
algebra map: it is the formal germ graph of the ordinary descendant potential evaluated
through the map. -/
theorem actualGenusZeroGiventalCone_snd_congr
    (A' : Type) [Ring A'] [Algebra ℂ A'] [_hA' : SupercommutativeRing A']
    [UniformSpace A'] [IsUniformAddGroup A'] [IsTopologicalRing A'] [T2Space A']
    (F F' : ℕ → Ideal A')
    (hTop : ((∀ w, IsComplete (SupercommutativeRing.grading (A := A') w : Set A')) ∧
      (∀ U ∈ nhds (0 : A'), ∃ n, (F n : Set A') ⊆ U)))
    (hTop' : ((∀ w, IsComplete (SupercommutativeRing.grading (A := A') w : Set A')) ∧
      (∀ U ∈ nhds (0 : A'), ∃ n, (F' n : Set A') ⊆ U)))
    (f f' : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA) →A[ℂ] A')
    (hCont : Continuous f) (hCont' : Continuous f')
    (hf : ∀ w r, (∀ d, r.val.coeff d ≠ 0 →
        novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) d = w) →
      f r ∈ SupercommutativeRing.grading (A := A') (w, 0))
    (hf' : ∀ w r, (∀ d, r.val.coeff d ≠ 0 →
        novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) d = w) →
      f' r ∈ SupercommutativeRing.grading (A := A') (w, 0))
    (hff : f = f') :
    letI := smoothOfRelativeDimension_dim Y
    (actualGenusZeroGiventalCone Y A hA φ degree cls hcls unitIndex hunit hone).2
        A' F hTop f hCont hf =
      (actualGenusZeroGiventalCone Y A hA φ degree cls hcls unitIndex hunit hone).2
        A' F' hTop' f' hCont' hf' := by
  subst hff
  rfl

end HodgeAtoms
