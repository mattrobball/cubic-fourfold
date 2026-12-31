module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A proper birational morphism over `Spec ℂ` is toroidal when every prescribed pair
of closed points admits toroidal charts whose source neighborhood is the exact inverse
image of the target neighborhood, and whose square with an actual toric morphism is
commutative and cartesian. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism"]
def HodgeAtoms.IsToroidalMorphism
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left]
    [IsSeparated W₁.hom]
    [LocallyOfFiniteType W₁.hom]
    [QuasiCompact W₁.hom]
    [IsIntegral W₂.left]
    [IsSeparated W₂.hom]
    [LocallyOfFiniteType W₂.hom]
    [QuasiCompact W₂.hom]
    (U₁ : W₁.left.Opens)
    (U₂ : W₂.left.Opens)
    (f : W₁ ⟶ W₂) : Prop :=
  HodgeAtoms.IsToroidalEmbedding W₁ U₁ ∧
    HodgeAtoms.IsToroidalEmbedding W₂ U₂ ∧
    IsProper f.left ∧
    ∃ i : Scheme.PartialIso W₁.left W₂.left,
      i.IsOver W₁.hom W₂.hom ∧
        f.left.toRationalMap = i.toRationalMap ∧
        ∀ q : W₂.left,
          IsClosed ({q} : Set W₂.left) →
            ∀ p : W₁.left,
              IsClosed ({p} : Set W₁.left) →
                f.left.base p = q →
                  ∃ c_q : HodgeAtoms.ToroidalChartAtPoint W₂ U₂ q,
                    ∃ c_p : HodgeAtoms.ToroidalChartAtPoint W₁ U₁ p,
                      ∃ τ : c_p.chart.X.X ⟶ c_q.chart.X.X,
                        ∃ f_restrict : c_p.chart.V.toScheme ⟶ c_q.chart.V.toScheme,
                          (c_p.chart.V : Set W₁.left) =
                              f.left.base ⁻¹' (c_q.chart.V : Set W₂.left) ∧
                            c_p.chart.V.ι ≫ f.left = f_restrict ≫ c_q.chart.V.ι ∧
                              @HodgeAtoms.IsToricMorphism c_p.chart.X.toComplex
                                c_q.chart.X.toComplex τ ∧
                                c_p.chart.eta ≫ τ.left =
                                    f_restrict ≫ c_q.chart.eta ∧
                                  IsPullback c_p.chart.eta f_restrict τ.left c_q.chart.eta
