module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.projective_line_chart_local_images

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))

/-- The integral fundamental class of the complex points of the projective line, normalized by the
chart simplices, is minus the image of the fundamental class of the complex orientation of
`ℙ(ℂ²)`. -/
theorem projectiveLine_fundamentalClass_eq_neg {_ : SmoothOfRelativeDimension 1 (Pline).hom}
    {_ : IsProjective (Pline).hom} {_ : ConnectedSpace (Pline).left} :
    Classical.choose (integral_complex_fundamental_class 1 Pline) =
      -(((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
            ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 1)⟩ :
              TopCat.of (Projectivization ℂ (Fin 2 → ℂ)) ⟶ TopCat.of (ComplexPoint Pline))).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom
          (projectiveComplexFundamentalClass 1)) := by
  let p : TopCat.of (Projectivization ℂ (Fin 2 → ℂ)) ⟶ TopCat.of (ComplexPoint Pline) :=
    TopCat.ofHom ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
      ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 1)⟩
  have hnat : (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Pline)) 2).hom
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map p).hom
        (projectiveComplexFundamentalClass 1)) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map p).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom
          (projectiveComplexFundamentalClass 1)) := by
    rw [TauCeti.uliftIntHomologyIso_hom, TauCeti.uliftIntHomologyIso_hom]
    exact ConcreteCategory.congr_hom
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map TauCeti.uliftIntIso.hom).naturality p)
      (projectiveComplexFundamentalClass 1)
  refine Eq.trans ?_ (congrArg Neg.neg hnat)
  exact ((Classical.choose_spec (integral_complex_fundamental_class 1 Pline)).2 _
    projectiveLineChartLocalImages).symm

end HodgeAtoms
