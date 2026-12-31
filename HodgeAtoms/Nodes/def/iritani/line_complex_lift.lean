module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.def.topological_line_bundle_on_points
public import HodgeAtoms.Nodes.def.integral_line_first_chern_class
import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern.api
import HodgeAtoms.Nodes.def.iritani.topological_line_lift

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Any map along which the integral topological Chern class lifts also
admits a lift of the complex first Chern class of the invertible sheaf. -/
theorem algebraicLineBundleComplexFirstChern_lift
    (Y : Over (Spec (CommRingCat.of ℂ))) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    {B : TopCat.{0}} (i : TopCat.of (ComplexPoint Y) ⟶ B)
    (h : ∃ c : B.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2,
      TopCat.singularCohomologyMap i 2 c =
        integralLineFirstChernClass (ComplexPoint Y) ℂ
          (topologicalLineBundleOnPoints Y L.obj
            (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber
          (Module.finrank_self ℂ)) :
    ∃ a : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      TopCat.singularCohomologyMap i 2 a = algebraicLineBundleComplexFirstChern Y L := by
  rw [algebraicLineBundleComplexFirstChern_eq]
  exact topological_line_lift_complex (ComplexPoint Y) ℂ
    (topologicalLineBundleOnPoints Y L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber
    (Module.finrank_self ℂ) i h

end HodgeAtoms
