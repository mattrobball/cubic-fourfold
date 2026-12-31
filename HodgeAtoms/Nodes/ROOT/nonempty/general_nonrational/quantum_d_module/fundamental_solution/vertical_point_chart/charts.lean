module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.family_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.chart_data

/-!
# Chart points from a presentation of the points of the curves
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {X U : StackInGroupoids.{0}} {n : ℕ}

variable (π : StackInGroupoids.Hom U X) (σ : StackInGroupoids.Hom X U) (i : Fin n)
  (g : X.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
  (F : SectionFamily (Pseudofunctor.CoGrothendieck.map π)
    (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (Pseudofunctor.CoGrothendieck.map g ⋙ familyTotal n)
    (Functor.whiskerLeft (Pseudofunctor.CoGrothendieck.map g) (familyTotalBase n)))
  (κ : Pseudofunctor.CoGrothendieck.map σ ⋙ Pseudofunctor.CoGrothendieck.map π ⟶ 𝟭 _)
  (hκ : ∀ z, F.sec ((Pseudofunctor.CoGrothendieck.map σ).obj z) ≫
      (familyTotal n).map ((Pseudofunctor.CoGrothendieck.map g).map (κ.app z)) =
    (familyTotalMarking n i).app ((Pseudofunctor.CoGrothendieck.map g).obj z))

include F hκ in
/-- A presentation of the points of the curves, with the marking given by `σ`, gives the chart
points. -/
theorem nonempty_pointSectionCharts : Nonempty (pointSectionCharts π σ i g) := by
  let Q := fun (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
    (P : PointedPrestableFamily (Spec R) n)
    (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
      yoneda.obj P.total) =>
    (nonempty_chartPoint π σ i g F κ hκ (z := ⟨Spec R, x⟩) (T := P.total) e).some
  exact ⟨{
    point R x P e _ _ := (Q R x P e).u
    mark R x P e _ _ := (Q R x P e).μ
    mark_base R x P e _ hm := (Q R x P e).mark_base (P.marking i) (hm i)
    cart R x P e hb _ := (Q R x P e).cart P.toBase hb
    arrow {R A} f x y t _ PA eA _ _ PR eR _ _ φ hφ _ _ := (Q A x PA eA).arrow (Q R y PR eR) t φ hφ }⟩

end HodgeAtoms.Stack
