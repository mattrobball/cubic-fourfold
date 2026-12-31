module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison

/-!
# The affine coordinates of a toroidal chart
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The affine component of a toroidal chart with target a product of an affine space and a split
torus is a smooth morphism over the complex numbers. -/
theorem smooth_chart_coordinates {W : Over 𝐒} [IsIntegral W.left] [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] {U : W.left.Opens} {p : W.left} {n : Type}
    {m : ℕ} (η : ToroidalChartAtPoint W U p)
    (e : η.chart.X.X ≅ 𝔸(n; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X) :
    Smooth ((η.chart.eta ≫ e.hom.left) ≫
        (fst (𝔸(n; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) ∧
      ((η.chart.eta ≫ e.hom.left) ≫
        (fst (𝔸(n; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) ≫ (𝔸(n; 𝐒) ↘ 𝐒) =
          η.chart.V.ι ≫ W.hom := by
  constructor
  · have := η.chart.eta_etale
    have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
    exact smooth_comp_fst_of_etale _
  · refine Eq.trans ?_ η.chart.eta_over_base
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (η.chart.eta ≫ ·) ?_))
    exact (congrArg (e.hom.left ≫ ·) (Over.w (fst (𝔸(n; 𝐒).asOver 𝐒)
      (splitTorusOver 𝐒 (Fin m)).X))).trans (Over.w e.hom)

end HodgeAtoms
