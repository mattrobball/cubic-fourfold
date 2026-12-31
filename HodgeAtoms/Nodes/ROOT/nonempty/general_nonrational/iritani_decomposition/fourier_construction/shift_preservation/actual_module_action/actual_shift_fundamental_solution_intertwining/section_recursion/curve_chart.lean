module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.chart_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_represent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_mark
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "at(" f "," z ")" => (CoGrothendieck.map f).obj z
/-- The map to `Y` of the stable map `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y) ((stableMapFamily Y n β).obj z).base.hom

theorem seidelCurveChart {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {U X : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack U) M(Y,n,β).X) :
    let z : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor :=
      ⟨U,fib[d,⟨op U⟩].obj ⟨⟨𝟙 U⟩⟩⟩
    ∀ (e : X ≅ (stableMapCurve Y n β).obj z) (p : X ⟶ U) (hp : e.hom ≫ stableMapCurveBase z = p),
    ∃ v : StackInGroupoids.Hom (schemeStack X) (twoFibreProductStack T.p T.q),
      IsTwoCartesian v (schemeStackMap p) (pulledCurves T.p T.q) d ∧
      Nonempty (Cell(schemeStack X,schemeStack Y.scheme;
        schemeStackMap (e.hom ≫ target(Y,n,β,z)), v.vcomp T.theory.F)) ∧
      ∀ (i : Fin n) (j : U ⟶ X) (_ : j ≫ p = 𝟙 U) (_ : j ≫ e.hom = (stableMapCurveMark i z).1)
        (σ : StackInGroupoids.Hom M(Y,n,β).X (twoFibreProductStack T.p T.q))
        (r : Cell(M(Y,n,β).X,M(Y,n,β).X; σ.vcomp (pulledCurves T.p T.q),
          Pseudofunctor.StrongTrans.id M(Y,n,β).X.toSchPseudofunctor)),
        (∀ (S : Scheme.{0}) (w : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩),
          μ.point T.p S (fib[σ,⟨op S⟩].obj w) ≫
            μ.familyMap (fib[T.p,⟨op S⟩].map ((r.hom.as.app ⟨op S⟩).toNatTrans.app w)) =
          (μ.family (fib[T.p,⟨op S⟩].obj w)).marking i) →
        Nonempty (Cell(schemeStack U,twoFibreProductStack T.p T.q;
          d.vcomp σ,(schemeStackMap j).vcomp v)) := by
  intro z e p hp
  let f := yoneda.map e.hom ≫ (μ.total z).inv
  have h : IsPullback f (yoneda.map p)
      (μ.family (fib[T.p,⟨op U⟩].obj z.fiber)).space.hom.hom (yoneda.map (𝟙 U)) := by
    apply IsPullback.of_horiz_isIso
    constructor
    dsimp only [f]
    rw [← μ.total_base z, Category.assoc, Iso.inv_hom_id_assoc, ← yoneda.map_comp, hp,
      yoneda.map_id, Category.comp_id]
  obtain ⟨V⟩ := nodeChartRepresent μ.toCurveStackModel T.p d (𝟙 U) p f h
  let hd : Cell(schemeStack U,M(Y,n,β).X; (schemeStackMap (𝟙 U)).vcomp d, d) := by
    rw [Stack.schemeStackMap_id_eq]
    exact Bicategory.leftUnitor (B := SchPseudofunctor.{0}) d
  refine ⟨V.v,?_,seidelChartTarget μ d p e.hom V,?_⟩
  · obtain ⟨sq,ha,hb,hc,_⟩ := V.cart.exists_square
    have hc' : IsTwoCartesian V.v (schemeStackMap p) (pulledCurves T.p T.q)
        ((schemeStackMap (𝟙 U)).vcomp d) := ⟨sq,ha,hb,hc⟩
    exact isTwoCartesian_of_iso_bottom hd hc'
  · intro i j hj he σ r hm
    have hmark : yoneda.map j ≫ f = yoneda.map (𝟙 U) ≫
        ((μ.family (fib[T.p,⟨op U⟩].obj z.fiber)).marking i).hom := by
      dsimp only [f]
      rw [← Category.assoc, ← yoneda.map_comp, he, ← μ.total_mark z i,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, yoneda.map_id, Category.id_comp]
    have hcart := nodeChartMark μ.toCurveStackModel T.p d (𝟙 U) p f V i j σ r.symm hm h hj hmark
    obtain ⟨c⟩ := hcart.twoCell
    exact ⟨(Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hd.symm σ) ≪≫ c⟩
end HodgeAtoms
