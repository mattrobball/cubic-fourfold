module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family_contains
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_class_ambient
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.ambient_of_hodge_line
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.dominant_family_open_range
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.point_of_residual
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.residual_line

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

set_option maxRecDepth 4096 in
/-- A family of surfaces dominating the parameter space has a member whose class is a rational
multiple of the hyperplane square. -/
@[blueprint "dominant_cubic_family_ambient_fiber"]
theorem dominantCubicFamilyAmbientFiber (F : CubicSurfaceFamily)
    (hF : Dense (Set.range F.toB)) :
    ∃ (b : ComplexPoint (Over.mk
        («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
      (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2),
      F.Contains b D ∧ cubicSurfaceClassAmbient b D := by
  have : Finite {d : Fin 6 →₀ ℕ // d.degree = 3} := (Finsupp.finite_of_degree_eq 3).to_subtype
  let : Fintype {d : Fin 6 →₀ ℕ // d.degree = 3} := Fintype.ofFinite _
  obtain ⟨O, hO, hne, hrange⟩ := exists_isOpen_subset_range_toB F hF
  obtain ⟨a₀, r, hr, Good, hGood, h⟩ := cubicHodgeLine_residual
  obtain ⟨a, ⟨haU, haG⟩, hhom, b, hb, hbO⟩ := exists_point_of_residual O hO hne
    (Metric.ball a₀ r) Good Metric.isOpen_ball ⟨a₀, Metric.mem_ball_self hr⟩ hGood
  obtain ⟨D, hFD⟩ := F.exists_contains_of_underlying_mem_range b (hrange hbO)
  obtain ⟨E, hE, hline⟩ := h a ⟨haU, haG⟩
  have hform (G : MvPolynomial (Fin 6) ℂ)
      (hG : G ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
      (hGa : G = ((TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).equivFun.symm a :
        MvPolynomial (Fin 6) ℂ)) :
      IsCubicFormPoint G hG (b.left ≫ «def.parameter_space_of_cubics».2.1.ι) := by
    subst hGa
    exact hb
  exact ⟨b, D, hFD, cubicSurfaceClassAmbient_of_hodgeLine E.form E.ne_zero E.mem_homogeneous
    E.smooth b D (hform _ _ hE) hline⟩

end HodgeAtoms
