module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_point_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.family_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.chart_point

/-!
# The chart points with their marked points
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
open MarkedCurveSections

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

/-- A point of the family over a chart, with the marked point given by `σ`. -/
structure chartPoint {z : X.toSchPseudofunctor.CoGrothendieck} {T : Scheme.{0}}
    (e : (familyOf ((Pseudofunctor.CoGrothendieck.map g).obj z).fiber).space.left.obj ≅
      yoneda.obj T) where
  /-- The object over the total space. -/
  u : U.toSchPseudofunctor.obj ⟨op T⟩
  /-- The arrow to the family over the chart. -/
  c : (Pseudofunctor.CoGrothendieck.map π).obj ⟨T, u⟩ ⟶ z
  hc : F.sec ⟨T, u⟩ ≫ (familyTotal n).map ((Pseudofunctor.CoGrothendieck.map g).map c) = e.inv
  /-- The marked point. -/
  μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ ⟨T, u⟩
  hμ : (Pseudofunctor.CoGrothendieck.map π).map μ ≫ c = κ.app z
  hb : yoneda.map μ.base =
    (familyTotalMarking n i).app ((Pseudofunctor.CoGrothendieck.map g).obj z) ≫ e.hom

include hκ in
/-- Every chart has a chart point. -/
theorem nonempty_chartPoint {z : X.toSchPseudofunctor.CoGrothendieck} {T : Scheme.{0}}
    (e : (familyOf ((Pseudofunctor.CoGrothendieck.map g).obj z).fiber).space.left.obj ≅
      yoneda.obj T) : Nonempty (chartPoint π σ i g F κ e) := by
  obtain ⟨u, c, hc⟩ := exists_chart_point π g F e
  obtain ⟨μ, hμ, hb⟩ := exists_chart_mark π σ i g F κ hκ e u c hc
  exact ⟨⟨u, c, hc, μ, hμ, hb⟩⟩

variable {π σ i g F κ}

/-- The marked point of a chart point lies over the marking of the chart. -/
theorem chartPoint.mark_base {z : X.toSchPseudofunctor.CoGrothendieck} {T : Scheme.{0}}
    {e : (familyOf ((Pseudofunctor.CoGrothendieck.map g).obj z).fiber).space.left.obj ≅
      yoneda.obj T} (Q : chartPoint π σ i g F κ e) (m : z.base ⟶ T)
    (hm : yoneda.map m ≫ e.inv =
      ((familyOf ((Pseudofunctor.CoGrothendieck.map g).obj z).fiber).marking i).hom) :
    Q.μ.base = m :=
  yoneda.map_injective (Q.hb.trans ((congrArg (· ≫ e.hom) (familyTotalMarking_app n i _)).trans
    ((Iso.comp_inv_eq e).1 hm).symm))

/-- The square of a chart point is 2-Cartesian. -/
theorem chartPoint.cart {z : X.toSchPseudofunctor.CoGrothendieck} {T : Scheme.{0}}
    {e : (familyOf ((Pseudofunctor.CoGrothendieck.map g).obj z).fiber).space.left.obj ≅
      yoneda.obj T} (Q : chartPoint π σ i g F κ e) (p : T ⟶ z.base)
    (hp : e.hom ≫ yoneda.map p =
      (familyOf ((Pseudofunctor.CoGrothendieck.map g).obj z).fiber).space.hom.hom) :
    IsTwoCartesian (projectiveBundlePoint (⟨T, Q.u⟩ : U.toSchPseudofunctor.CoGrothendieck))
      (schemeStackMap p) π (projectiveBundlePoint z) :=
  isTwoCartesian_chart π g F e Q.u Q.c Q.hc p (hp.trans (familyTotalBase_app n _).symm)

/-- Maps of charts lift to arrows of chart points compatible with the marked points. -/
theorem chartPoint.arrow {z z' : X.toSchPseudofunctor.CoGrothendieck} {T T' : Scheme.{0}}
    {e : (familyOf ((Pseudofunctor.CoGrothendieck.map g).obj z).fiber).space.left.obj ≅
      yoneda.obj T} (Q : chartPoint π σ i g F κ e)
    {e' : (familyOf ((Pseudofunctor.CoGrothendieck.map g).obj z').fiber).space.left.obj ≅
      yoneda.obj T'} (Q' : chartPoint π σ i g F κ e')
    (t : z ⟶ z') (φ : T ⟶ T')
    (hφ : e.hom ≫ yoneda.map φ =
      ((familyHom ((Pseudofunctor.CoGrothendieck.map g).map t).fiber).left.hom ≫
        pullback.fst (familyOf ((Pseudofunctor.CoGrothendieck.map g).obj z').fiber).space.hom.hom
          (AlgSpace.ofScheme.map t.base).hom) ≫ e'.hom) :
    ∃ a : (⟨T, Q.u⟩ : U.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T', Q'.u⟩,
      a.base = φ ∧ Q.μ ≫ a = (Pseudofunctor.CoGrothendieck.map σ).map t ≫ Q'.μ :=
  exists_chart_arrow π σ g F κ e Q.u Q.c Q.hc Q.μ Q.hμ e' Q'.u Q'.c Q'.hc Q'.μ Q'.hμ t φ hφ

end HodgeAtoms.Stack
