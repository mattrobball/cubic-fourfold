module
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_triangle
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_arrow
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_eval.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.relative_cone_lift_projection_agrees.api
public meta import HodgeAtoms.Blueprint.Attr
public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "sch(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from schemeStackMap f)
local notation "η(" U ")" => (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)
local notation "ar(" A "," t "," f "," e ")" => ((coGrothendieckMapIso e).hom.app η(A) ≫
  (map t).map (schemeStackHomT (A) (𝟙 (A) ≫ f)))

set_option backward.isDefEq.respectTransparency false in
/-- A compatible projection of cone chart lifts induces the commuting
triangle of arrows at the test point, including its prescribed 2-cell. -/
theorem regularSpecialization_frameProjection {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {T T' : Scheme.{0}}
    {t : StackInGroupoids.Hom (schemeStack T) X}
    (b : RelativeConeChartLift (p := p) t) (u : T' ⟶ T) (hu : Etale u)
    (r : RelativeConeChartLift (p := p) ((schemeStackMap u).vcomp t))
    (q : NormalSheafChartChange p coneSchemeMapComp r.chart b.chart)
    (h : r.map ≫ q.ambient.chartMap = u ≫ b.map)
    (hp : RelativeConeLiftProjectionAgrees r (restrictConeChartLift b u hu) q h) :
    ar(T',r.chart.toSource,r.map,r.overSource.symm) ≫
      ar(r.chart.U,b.chart.toSource,q.ambient.chartMap,q.sourceCell) =
    evalArrow t u ≫ ar(T,b.chart.toSource,b.map,b.overSource.symm) := by
  have H := (relativeConeLiftProjectionAgrees_iff r (restrictConeChartLift b u hu) q h).mp hp
  refine (regularSpecialization_frameTriangle (X := X) ((schemeStackMap u).vcomp t) r.chart.toSource b.chart.toSource r.map q.ambient.chartMap (u ≫ b.map) r.overSource q.sourceCell
    (restrictConeChartLift b u hu).overSource h
    H).trans ?_
  have hs := regularSpecialization_frameArrow (X := X) (A := T') (B := T) (C := b.chart.U) (sch(u) ≫ t) t b.chart.toSource u b.map
    (Iso.refl _) b.overSource.symm
  erw [Iso.refl_symm, Iso.trans_refl] at hs
  rw [coGrothendieckMapIso_hom_app, regularSpecialization_frameEval] at hs
  simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
    CategoryTheory.Cat.Hom.toNatTrans_id, NatTrans.id_app, CategoryTheory.Functor.map_id] at hs
  erw [Category.id_comp (evalArrow t u)] at hs
  exact hs.symm
end HodgeAtoms.Stack
