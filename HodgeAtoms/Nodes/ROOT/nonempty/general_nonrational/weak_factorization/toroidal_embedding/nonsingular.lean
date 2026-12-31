module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding

@[expose] public section

open AlgebraicGeometry CategoryTheory

/-- A toroidal embedding over `Spec ℂ` whose structure morphism is smooth. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.nonsingular"]
def HodgeAtoms.IsNonsingularToroidalEmbedding
    (W : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral W.left]
    [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom]
    (U : W.left.Opens) : Prop :=
  HodgeAtoms.IsToroidalEmbedding W U ∧ Smooth W.hom
