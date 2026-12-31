module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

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

/-- Restricting a composite with a map from a scheme along a map of schemes. -/
theorem restrict_vcomp {S : Scheme.{u}} {Z : StackInGroupoids.{u}} {T V W : Over S}
    (v : T ⟶ V) (n : V ⟶ W) (p : StackInGroupoids.Hom (schemeStack W.left) Z) :
    sch(v ≫ n).vcomp p = sch(v).vcomp (sch(n).vcomp p) := by
  have h : sch(v ≫ n) = sch(v).vcomp sch(n) := (ofPresheafHom_yoneda_comp v.left n.left).symm
  exact (congrArg (fun a => Pseudofunctor.StrongTrans.vcomp a p) h).trans
    (strongTrans_vcomp_assoc sch(v) sch(n) p)

/-- A 2-isomorphism from a map through a scheme can be restricted along a map of schemes. -/
theorem nonempty_restrict_cell_left {S : Scheme.{u}} {Z : StackInGroupoids.{u}} {T V W : Over S}
    (v : T ⟶ V) {n : V ⟶ W} {p : StackInGroupoids.Hom (schemeStack W.left) Z}
    {q : StackInGroupoids.Hom (schemeStack V.left) Z}
    (θ : Cell(schemeStack V.left, Z; sch(n).vcomp p, q)) {n' : T ⟶ W} (hn : v ≫ n = n') :
    Nonempty (Cell(schemeStack T.left, Z; sch(n').vcomp p, sch(v).vcomp q)) := by
  subst hn
  exact ⟨@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (restrict_vcomp v n p) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) sch(v) θ⟩

/-- A 2-isomorphism between two maps out of a scheme can be restricted along a map of schemes. -/
theorem nonempty_restrict_cell {S : Scheme.{u}} {Z : StackInGroupoids.{u}} {T V W W' : Over S}
    (v : T ⟶ V) {n : V ⟶ W} {m : V ⟶ W'} {p : StackInGroupoids.Hom (schemeStack W.left) Z}
    {q : StackInGroupoids.Hom (schemeStack W'.left) Z}
    (θ : Cell(schemeStack V.left, Z; sch(n).vcomp p, sch(m).vcomp q))
    {n' : T ⟶ W} {m' : T ⟶ W'} (hn : v ≫ n = n') (hm : v ≫ m = m') :
    Nonempty (Cell(schemeStack T.left, Z; sch(n').vcomp p, sch(m').vcomp q)) := by
  subst hn hm
  exact ⟨@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (restrict_vcomp v n p) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) sch(v) θ ≪≫
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (restrict_vcomp v m q)).symm⟩

end HodgeAtoms
