module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety

/-!
# Toric morphisms between the existing toric varieties

The predicate below uses the specified torus embeddings and actions on the two
`ToricVariety` values. Its witness is a morphism of the Tau Ceti split tori
`TauCeti.SplitTorus.groupScheme ℂ (Fin r)` in the category of group objects over `Spec ℂ`,
and the two equations are equalities of morphisms over `Spec ℂ`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A morphism over `Spec ℂ` between two existing toric varieties is toric when
there is a homomorphism of their specified algebraic tori whose underlying map
commutes with the specified embeddings and along which the morphism is
equivariant for the specified torus actions. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism"]
def HodgeAtoms.IsToricMorphism {X X' : HodgeAtoms.ToricVariety}
    (φ : X.X ⟶ X'.X) : Prop :=
  ∃ (g : TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank) ⟶
      TauCeti.SplitTorus.groupScheme ℂ (Fin X'.rank)),
    X.embedding ≫ φ =
        (Grp.forget (Over 𝐒)).map g ≫ X'.embedding ∧
      ((Grp.forget (Over 𝐒)).map g ⊗ₘ φ) ≫ X'.action.smul =
        X.action.smul ≫ φ
