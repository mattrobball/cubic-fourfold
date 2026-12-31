module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_pastes
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_chart_lift_data
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_etale_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pairs_of_scheme_maps
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.normalized_cells

/-!
# The section pairs of a chart with a torus action

A chart `W` of `X` with an action of the torus `G` compatible with the action on `X` gives the chart
`G ×_S W` of `G ×_S X`, and the two maps from it to `X` lie over the projection and the action map
`G ×_S W ⟶ W`. For an equivariant map `i : F ⟶ X` from the trivial action, these lie in squares with
the chart `G ×_S (F ×_X W)`.
-/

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
/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)

local notation "GProd(" G ", " Y ")" => StackOver.X (groupSchemeActionProduct (Grp.X G) (OnBase Y))
local notation "GProj(" G ", " Y ")" =>
  groupSchemeActionProjectionPseudofunctor (Grp.X G) (OnBase Y)

local notation "unitSec(" G "," V ")" => (λ_ V).inv ≫ η[Grp.X G] ▷ V
/-- The map from `G ×_S W` to `G ×_S X`. -/
local notation "GLift(" G ", " X ", " W ")" =>
  actionProductLiftOfSchemes G W (fst (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left
    (snd (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left ((Over.w _).trans (Over.w _).symm)

/-- A 2-isomorphism of the second coordinates, on the unit section of `G ×_S W`, lifts to `G ×_S X`. -/
private theorem exists_unit_lift {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    (α : Cell(ofAlgSpace W.object.V, (OnBase X).X;
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (W.chart.hom ≫ AlgSpace.ofScheme.map
        (unitSec(G, Chart(W, (OnBase X).toBase))).left).hom) GLift(G, X, W)).vcomp GProj(G, X),
      (W.object.v.vcomp (trivialDmStackGroupAction G X).unitMap).vcomp GProj(G, X))) :
    ∃ ν : Cell(ofAlgSpace W.object.V, GProd(G, X);
        Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (W.chart.hom ≫ AlgSpace.ofScheme.map
          (unitSec(G, Chart(W, (OnBase X).toBase))).left).hom) GLift(G, X, W),
        W.object.v.vcomp (trivialDmStackGroupAction G X).unitMap),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν GProj(G, X) = α :=
  exists_cell_to_groupProduct (K := ofAlgSpace W.object.V) G _ _ (unitSection_lift_fst G W) α

/-- A 2-isomorphism of the second coordinates, on the map `G ×_S W' ⟶ G ×_S W`, lifts to `G ×_S X`. -/
private theorem exists_whisker_lift {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (WF : SchemeChartEtaleObjectData (OnBase F).X.toSchPseudofunctor)
    (WX : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    (incl : Chart(WF, (OnBase F).toBase) ⟶ Chart(WX, (OnBase X).toBase))
    (α : Cell(schemeStack (G.X ⊗ Chart(WF, (OnBase F).toBase)).left, (OnBase X).X;
      (Pseudofunctor.StrongTrans.vcomp
        (ofPresheafHom (AlgSpace.ofScheme.map (G.X ◁ incl).left).hom) GLift(G, X, WX)).vcomp
          GProj(G, X),
      (GLift(G, F, WF).vcomp (groupSchemeActionProductMap G.X i).left).vcomp GProj(G, X))) :
    ∃ ν : Cell(schemeStack (G.X ⊗ Chart(WF, (OnBase F).toBase)).left, GProd(G, X);
        Pseudofunctor.StrongTrans.vcomp
          (ofPresheafHom (AlgSpace.ofScheme.map (G.X ◁ incl).left).hom) GLift(G, X, WX),
        GLift(G, F, WF).vcomp (groupSchemeActionProductMap G.X i).left),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν GProj(G, X) = α :=
  exists_cell_to_groupProduct (K := schemeStack (G.X ⊗ Chart(WF, (OnBase F).toBase)).left) G _ _
    (whiskerLeft_lift_fst G i WF WX incl) α

/-- For a chart `W` of `X` with an action of the split torus `G` compatible with the action on `X`, the
torus fixes the part of `W` over `F`, and the chart `G ×_S W` of `G ×_S X` gives section pairs over
the projection and over the action map which lie in squares with `G ×_S (F ×_X W)`. -/
theorem exists_action_sectionPairs {S : Scheme.{u}} {G : Grp (Over S)} (hG : IsSplitTorusOver G)
    {F X : FppfSliceStack S} (i : StackOver.Hom (OnBase F) (OnBase X))
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (hGF : IsDeligneMumford GProd(G, F)) (hGX : IsDeligneMumford GProd(G, X))
    (act : StackInGroupoids.Hom GProd(G, X) (OnBase X).X)
    (fix : Cell(GProd(G, F), (OnBase X).X; GProj(G, F).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp act))
    (ηa : Cell((OnBase X).X, (OnBase X).X; (trivialDmStackGroupAction G X).unitMap.vcomp act,
      Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor))
    (hunit : IsFixingUnitCompatible G i act fix ηa)
    (c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX)) (hAff : IsAffine c.target.U)
    (M : ModObj G.X Chart(c.target, (OnBase X).toBase))
    (θ : Cell(schemeStack (G.X ⊗ Chart(c.target, (OnBase X).toBase)).left, (OnBase X).X;
      (ofPresheafHom (yoneda.map (γ[G.X, Chart(c.target, (OnBase X).toBase)]).left)).vcomp
        c.target.toX,
      (actionProductLiftOfSchemes G c.target (fst G.X Chart(c.target, (OnBase X).toBase)).left
        (snd G.X Chart(c.target, (OnBase X).toBase)).left
        ((Over.w _).trans (Over.w _).symm)).vcomp act))
    (incl : Chart(c.source, (OnBase F).toBase) ⟶ Chart(c.target, (OnBase X).toBase))
    (hincl : incl.left = c.schemeMap) :
    ((G.X ◁ incl) ≫ γ[G.X, Chart(c.target, (OnBase X).toBase)] =
      snd G.X Chart(c.source, (OnBase F).toBase) ≫ incl) ∧
    ∃ (QF : AlgebraicSpaceEtaleObject GProd(G, F).toSchPseudofunctor)
      (QX : AlgebraicSpaceEtaleObject GProd(G, X).toSchPseudofunctor)
      (eF : QF.V ≅ AlgSpace.ofScheme.obj (G.X ⊗ Chart(c.source, (OnBase F).toBase)).left)
      (eX : QX.V ≅ AlgSpace.ofScheme.obj (G.X ⊗ Chart(c.target, (OnBase X).toBase)).left)
      (τ : ((sectionPairFunctor GProj(G, F) hF hGF).obj c.source.object).obj.obj (op QF))
      (σ₁ : ((sectionPairFunctor GProj(G, X) hX hGX).obj c.target.object).obj.obj (op QX))
      (σ₂ : ((sectionPairFunctor act hX hGX).obj c.target.object).obj.obj (op QX))
      (τ' : ((sectionPairFunctor (groupSchemeActionProductMap G.X i).left hGX hGF).obj
        QX).obj.obj (op QF)),
      (∀ W' : AlgebraicSpaceEtaleObject GProd(G, F).toSchPseudofunctor,
        Function.Bijective (fun a : W' ⟶ QF =>
          ((sectionPairFunctor GProj(G, F) hF hGF).obj c.source.object).obj.map a.op τ)) ∧
      Nonempty (Cell(ofAlgSpace QX.V, schemeStack G.X.left;
        QX.v.vcomp (actFst (S := S) (G := G.X) (OnBase X).toBase),
        ofPresheafHom (eX.hom.hom ≫
          yoneda.map (fst G.X Chart(c.target, (OnBase X).toBase)).left))) ∧
      Nonempty (Cell(ofAlgSpace QF.V, schemeStack G.X.left;
        QF.v.vcomp (actFst (S := S) (G := G.X) (OnBase F).toBase),
        ofPresheafHom (eF.hom.hom ≫
          yoneda.map (fst G.X Chart(c.source, (OnBase F).toBase)).left))) ∧
      σ₁.1 = eX.hom ≫ AlgSpace.ofScheme.map
        (snd G.X Chart(c.target, (OnBase X).toBase)).left ≫ c.target.chart.inv ∧
      σ₂.1 = eX.hom ≫ AlgSpace.ofScheme.map
        (γ[G.X, Chart(c.target, (OnBase X).toBase)]).left ≫ c.target.chart.inv ∧
      τ'.1 = eF.hom ≫ AlgSpace.ofScheme.map (G.X ◁ incl).left ≫ eX.inv ∧
      IsSectionPairSquare hF hX hGF hGX i.left GProj(G, X) GProj(G, F)
        (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i)
        c.square τ σ₁ τ' ∧
      IsSectionPairSquare hF hX hGF hGX i.left act GProj(G, F)
        (groupSchemeActionProductMap G.X i).left fix c.square τ σ₂ τ' := by
  have hLU : IsRepresentableWith (HoldsViaSome @Etale) GLift(G, F, c.source) :=
    actionProductLift_isRepresentableEtale G c.source
  have hLX : IsRepresentableWith (HoldsViaSome @Etale) GLift(G, X, c.target) :=
    actionProductLift_isRepresentableEtale G c.target
  let Us : Over S := Chart(c.source, (OnBase F).toBase)
  let Vs : Over S := Chart(c.target, (OnBase X).toBase)
  refine Nonempty.elim (nonempty_unitSection_point G c.source) fun ζ => ?_
  have hsqr : c.source.chart.inv ≫ c.square.1 =
      AlgSpace.ofScheme.map incl.left ≫ c.target.chart.inv :=
    (chart_square_fst c).trans (congrArg (fun m => AlgSpace.ofScheme.map m ≫ _) hincl.symm)
  have hu := paste_unit_points (F := (OnBase F).X) (X := (OnBase X).X)
    (F' := GProd(G, F)) (X' := GProd(G, X))
    (i := i.left) (p := GProj(G, X)) (a := act) (g := GProj(G, F))
    (j := (groupSchemeActionProductMap G.X i).left) (uF := (trivialDmStackGroupAction G F).unitMap)
    (uX := (trivialDmStackGroupAction G X).unitMap)
    (actionProductProjectionCell G i) fix (unitProductSquareCell G i)
    (eqToIso (trivialDmStackGroupAction G X).unitMap_snd) ηa hunit
  have h := exists_sectionPairs_of_scheme_maps hG hF hX hGF hGX hsep
    i.left GProj(G, X) act GProj(G, F) (groupSchemeActionProductMap G.X i).left
    (groupProductProjection_faithful G) (actionProductProjectionCell G i) fix
    (trivialDmStackGroupAction G F).unitMap (trivialDmStackGroupAction G X).unitMap
    (unitProductSquareCell G i) (eqToIso (trivialDmStackGroupAction G X).unitMap_snd) ηa
    hu c.target hAff c.source c.square incl.left hsqr Us
    GLift(G, F, c.source) hLU GLift(G, X, c.target) hLX (snd G.X Us).left
    (actionProductLiftOfSchemes_sndIso G c.source (fst G.X Us).left (snd G.X Us).left
      ((Over.w _).trans (Over.w _).symm)).symm
    (snd G.X Vs).left (γ[G.X, Vs]).left
    (actionProductLiftOfSchemes_sndIso G c.target (fst G.X Vs).left (snd G.X Vs).left
      ((Over.w _).trans (Over.w _).symm)).symm θ (G.X ◁ incl).left
    (congrArg CommaMorphism.left (whiskerLeft_snd G.X incl)) (unitSec(G, Vs)).left
    (congrArg CommaMorphism.left (unitSection_snd G)) (congrArg CommaMorphism.left (unitSection_smul G M))
    (exists_unit_lift G c.target)
    (exists_whisker_lift G i c.source c.target incl)
    (unitSec(G, Us)).left (unitSection_fst_left G) (congrArg CommaMorphism.left (unitSection_snd G)) _ ζ
    incl.left (congrArg CommaMorphism.left (unitSection_naturality G incl)).symm
    (actFst (S := S) (G := G.X) (OnBase X).toBase) (actFst (S := S) (G := G.X) (OnBase F).toBase)
    (fst G.X Vs).left (fst G.X Us).left (actionProductLiftOfSchemes_fstIso G c.target _ _ _)
    (actionProductLiftOfSchemes_fstIso G c.source _ _ _)
    (fun τ hτ => actionProductLift_sectionPair_bijective G hF hGF c.source hLU τ hτ)
  exact ⟨Over.OverMorphism.ext h.1, h.2⟩

end HodgeAtoms
