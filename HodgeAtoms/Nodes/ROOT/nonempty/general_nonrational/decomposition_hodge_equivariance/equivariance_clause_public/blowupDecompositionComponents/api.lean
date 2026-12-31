module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))

/-- Unfolding equation for `blowupDecompositionComponents`: in the setting of
`iritani_decomposition`, it is the pair consisting of `dec` on the base summand, transported
to the blowup variety, and of `dec` on each center summand, transported to the center and
then to the blowup variety. -/
theorem blowupDecompositionComponents_eq_def
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n) :
    blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn =
      let HXt := ⨁ k : ℕ, (Singular.Cohomology ℚ
        (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) k : Type)
      let HX := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)
      let HZ := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k : Type)
      let ZO : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ X.over.hom)
      let ezTop : TopCat.of (ComplexPoint ZO) ⟶ TopCat.of (ComplexPoint Z.over) :=
        TopCat.ofHom (Point.continuousMap eZ.inv)
      let toZO : HZ →ₗ[ℚ] ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint ZO)) k : Type) :=
        DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k ezTop)
      let BO : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ X.over.hom)
      let blTop : TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over) ⟶
          TopCat.of (ComplexPoint BO) :=
        TopCat.ofHom (Point.continuousMap (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim)))
      let toXt : (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint BO)) k : Type)) →ₗ[ℚ]
          HXt :=
        DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k blTop)
      let comps := @blowupDecompositionMapComponents _ X.over.hom n r hn _ I hnZ hr hrn
      let decX : HX →ₗ[ℚ] HXt := toXt ∘ₗ comps.1
      let decZ (j : Fin (r - 1)) : HZ →ₗ[ℚ] HXt := toXt ∘ₗ comps.2 j ∘ₗ toZO
      (decX, decZ) := by
  rfl

end HodgeAtoms
