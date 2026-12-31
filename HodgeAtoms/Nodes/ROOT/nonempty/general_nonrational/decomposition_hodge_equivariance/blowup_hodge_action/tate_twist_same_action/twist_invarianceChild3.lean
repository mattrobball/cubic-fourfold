module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.geometricHodgeFacts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.Bigrading

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open TauCeti TauCeti.Hodge HodgeAtoms.CircleAction HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

/-- For a smooth projective integral scheme `X` over `Spec ℂ`, the canonical rational Hodge
structure on the total rational singular cohomology of `X(ℂ)` has bidegree `(p, q)` equal to the
preimage, along `totalBettiToDeRham`, of the image of `hodgePiece X p q (p + q)` in degree
`p + q`, when `p` and `q` are nonnegative, and equal to zero otherwise. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invariance.child3"]
def canonicalRationalHodgeStructure (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    Bigrading
      (ℂ ⊗[ℚ]
        (⨁ k : ℕ,
          (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))
      (latticeConjugation
        (isBaseChange_ratTensorMap ℂ
          (⨁ k : ℕ,
            (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))) :=
  let H :=
    ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)
  { piece := fun pq =>
      if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
        ((hodgePiece X pq.1 pq.2 ((pq.1 + pq.2).toNat : ℤ)).map
          (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ))
            (pq.1 + pq.2).toNat)).comap (totalBettiToDeRham X)
      else
        (⊥ : Submodule ℂ (ℂ ⊗[ℚ] H))
    isInternal := ((geometricHodgeFacts).1 X).2.1
    finite_support := ((geometricHodgeFacts).1 X).2.2.1
    conj_piece := ((geometricHodgeFacts).1 X).2.2.2 }

end
