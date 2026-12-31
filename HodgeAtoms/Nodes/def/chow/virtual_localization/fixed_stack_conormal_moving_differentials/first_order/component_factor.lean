module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedInclusion
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedStack_isDM
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.fixed_point_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.component_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_field_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_point_factor

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- The split torus of rank `r` over `R`. -/
local notation "Tor(" R ", " r ")" => splitTorusOver (Spec (CommRingCat.of R)) (ULift (Fin r))
/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)
/-- The map of stacks given by a map of schemes over the base. -/
local notation "sch(" f ")" => ofPresheafHom (yoneda.map (CommaMorphism.left f))
/-- The map from `G ×_S W` to `G ×_S X`. -/
local notation "GLift(" G ", " X ", " W ")" =>
  actionProductLiftOfSchemes G W (fst (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left
    (snd (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left ((Over.w _).trans (Over.w _).symm)
local notation "GProd(" G ", " Y ")" => StackOver.X (groupSchemeActionProduct (Grp.X G) (OnBase Y))
/-- The unit section of `G ×_S V`. -/
local notation "unitSec(" G "," V ")" => (λ_ V).inv ≫ η[Grp.X G] ▷ V
/-- The global functions vanishing on a closed subscheme of an affine scheme. -/
local notation "van(" j ")" =>
  (Scheme.Hom.ker j).ideal ⟨⊤, isAffineOpen_top _⟩
/-- The pullback to the source chart of the differential of a function on the target chart. -/
local notation "sec(" i "; " hX ", " hF "; " t "; " c ", " b ")" =>
  dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF (RelativeDifferentialChart.square c))
    (((dmModulePullbackAdj i hX hF).unit.app (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).1).val.app
        (op (SchemeChartEtaleObjectData.object (RelativeDifferentialChart.target c)))
      ((sheafDifferentialPair
        (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).2.d
          (dmChartFunction (RelativeDifferentialChart.target c) b)))

/-- The action of the coordinate torus on the ambient stack. -/
local notation "CoordAct(" D ", " k ", " r ")" =>
  (((EquivariantDMStack.action (EquivariantFixedComponentData.space D)).restrictGroup
    (yonedaGrp.map (EquivariantFixedComponentData.isogeny D))).restrictGroup
      (yonedaGrp.map (Iso.hom (splitTorusOverSpecIso k (ULift.{0} (Fin r))))))

/-- Let `T` be a scheme with a map to the target of a Cartesian chart of a fixed component which is
isomorphic to its translates by the torus, and whose image lies in the source of the chart. Then the
map factors through the source. -/
theorem EquivariantFixedComponentData.exists_chart_factor_of_iso {k : Type} [Field k] {r : ℕ}
    (D : EquivariantFixedComponentData k r)
    (c : RelativeDifferentialChart (f := D.fixedInclusion.left) (hX := D.fixedStack_isDM.1)
      (hY := D.space.isDM.1)) (hc : IsDmCartesianChart c)
    (T : Over (Spec (CommRingCat.of k)))
    (x : T ⟶ Chart(c.target, (OnBase D.space.stack).toBase))
    (hx : Nonempty (Cell(schemeStack (Tor(k, r).X ⊗ T).left, (OnBase D.space.stack).X;
      sch(snd _ _ ≫ x).vcomp c.target.toX, sch(Tor(k, r).X ◁ x).vcomp
        (GLift(Tor(k, r), D.space.stack, c.target).vcomp
          (coherentActionMorphism (X := D.space.stack) CoordAct(D, k, r)).left))))
    (hr : Set.range x.left ⊆ Set.range c.schemeMap) :
    ∃ g : T.left ⟶ c.source.U, g ≫ c.schemeMap = x.left := by
  letI := (torusReparametrizations_isFiltered D.torus.property).1
  obtain ⟨z, ⟨ez⟩⟩ := D.exists_fixedStack_point_of_iso c.target T x hx
  obtain ⟨y, ⟨ey⟩⟩ := D.exists_component_point T.left z (fun t => by
    obtain ⟨K, hK, w, y, hw, ⟨e⟩⟩ := exists_field_points_of_range_subset c x.left hr t
    exact ⟨K, hK, w, y, hw, ⟨e ≪≫
      (D.space.toStackOver.X.toSchPseudofunctor.map ⟨w.op⟩).toFunctor.mapIso ez.symm⟩⟩)
  exact hc.exists_schemeMap_factor x.left y (ey ≪≫ ez)

end HodgeAtoms
