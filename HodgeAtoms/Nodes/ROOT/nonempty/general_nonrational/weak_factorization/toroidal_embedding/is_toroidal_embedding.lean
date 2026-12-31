module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_chart

/-!
# Toroidal embeddings

An open subscheme of an integral, separated, finite-type scheme over `Spec ℂ`
is a toroidal embedding when every closed point admits an existing toroidal chart.
Chart existence is a proposition; no family of chosen charts is part of the data.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

/-- Every closed point of `W` admits a toric chart that is toroidal for `U`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding"]
def HodgeAtoms.IsToroidalEmbedding
    (W : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral W.left]
    [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom]
    (U : W.left.Opens) : Prop :=
  ∀ p : W.left, IsClosed ({p} : Set W.left) →
    Nonempty (HodgeAtoms.ToroidalChartAtPoint W U p)
