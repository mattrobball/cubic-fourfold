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
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.restrict_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

/-!
# The section pairs of the scheme of isomorphisms between points and their translates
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
/-- The map of stacks given by a map of schemes over the base. -/
local notation "sch(" f ")" => ofPresheafHom (yoneda.map (CommaMorphism.left f))
/-- The map from `G ×_S W` to `G ×_S X`. -/
local notation "GLift(" G ", " X ", " W ")" =>
  actionProductLiftOfSchemes G W (fst (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left
    (snd (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left ((Over.w _).trans (Over.w _).symm)

/-- The chart `V` of `G ×_S X` given by an étale map to `G ×_S W`. -/
local notation "VLift(" m ", " G ", " X ", " W ")" =>
  Pseudofunctor.StrongTrans.vcomp sch(m) GLift(G, X, W)

/-- A map to the chart `V`, followed by the map to `G ×_S X`, factors through `G ×_S W`. -/
theorem vcomp_groupoidChart {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor) {V T : Over S}
    (m : V ⟶ G.X ⊗ Chart(W, (OnBase X).toBase)) {A : AlgSpace.{u}}
    (a : A ⟶ AlgSpace.ofScheme.obj T.left) (t : T ⟶ V) {b : T ⟶ G.X ⊗ Chart(W, (OnBase X).toBase)}
    (hb : t ≫ m = b) :
    Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (a ≫ AlgSpace.ofScheme.map t.left).hom)
        VLift(m, G, X, W) =
      Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (a ≫ AlgSpace.ofScheme.map b.left).hom)
        GLift(G, X, W) := by
  subst hb
  have h : ofPresheafHom (a ≫ AlgSpace.ofScheme.map (t ≫ m).left).hom =
      Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (a ≫ AlgSpace.ofScheme.map t.left).hom)
        sch(m) := by
    refine Eq.trans ?_ (ofPresheafHom_comp_algSpace (A := A) (B := AlgSpace.ofScheme.obj V.left)
      (C := AlgSpace.ofScheme.obj (G.X ⊗ Chart(W, (OnBase X).toBase)).left)
      (a ≫ AlgSpace.ofScheme.map t.left).hom (yoneda.map m.left))
    have h0 : a ≫ AlgSpace.ofScheme.map (t ≫ m).left =
        (a ≫ AlgSpace.ofScheme.map t.left) ≫ AlgSpace.ofScheme.map m.left := by
      rw [Category.assoc, ← Functor.map_comp, Over.comp_left]
    exact congrArg (fun k : A ⟶ AlgSpace.ofScheme.obj
      (G.X ⊗ Chart(W, (OnBase X).toBase)).left => ofPresheafHom k.hom) h0
  exact (strongTrans_vcomp_assoc _ sch(m) GLift(G, X, W)).symm.trans
    (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k GLift(G, X, W)) h.symm)

/-- A 2-isomorphism of the second coordinates, on the unit section of `G ×_S W`, lifts to `G ×_S X`. -/
private theorem exists_unit_lift_groupoid {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor) {V : Over S}
    (m : V ⟶ G.X ⊗ Chart(W, (OnBase X).toBase)) (u : Chart(W, (OnBase X).toBase) ⟶ V)
    (hu : u ≫ m = unitSec(G, Chart(W, (OnBase X).toBase)))
    (α : Cell(ofAlgSpace W.object.V, (OnBase X).X;
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (W.chart.hom ≫ AlgSpace.ofScheme.map
        u.left).hom) VLift(m, G, X, W)).vcomp GProj(G, X),
      (W.object.v.vcomp (trivialDmStackGroupAction G X).unitMap).vcomp GProj(G, X))) :
    ∃ ν : Cell(ofAlgSpace W.object.V, GProd(G, X);
        Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (W.chart.hom ≫ AlgSpace.ofScheme.map
          u.left).hom) VLift(m, G, X, W),
        W.object.v.vcomp (trivialDmStackGroupAction G X).unitMap),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν GProj(G, X) = α := by
  have key := vcomp_groupoidChart G W m W.chart.hom u hu
  exact exists_cell_to_groupProduct (K := ofAlgSpace W.object.V) G _ _
    ((congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k
      (actFst (S := S) (G := G.X) (OnBase X).toBase)) key).trans (unitSection_lift_fst G W)) α

/-- A 2-isomorphism of the second coordinates, on the map `G ×_S W' ⟶ G ×_S W`, lifts to `G ×_S X`. -/
private theorem exists_whisker_lift_groupoid {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (WF : SchemeChartEtaleObjectData (OnBase F).X.toSchPseudofunctor)
    (WX : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    (incl : Chart(WF, (OnBase F).toBase) ⟶ Chart(WX, (OnBase X).toBase)) {V : Over S}
    (m : V ⟶ G.X ⊗ Chart(WX, (OnBase X).toBase))
    (s₀ : G.X ⊗ Chart(WF, (OnBase F).toBase) ⟶ V) (hs₀ : s₀ ≫ m = G.X ◁ incl)
    (α : Cell(schemeStack (G.X ⊗ Chart(WF, (OnBase F).toBase)).left, (OnBase X).X;
      (Pseudofunctor.StrongTrans.vcomp
        (ofPresheafHom (AlgSpace.ofScheme.map s₀.left).hom) VLift(m, G, X, WX)).vcomp
          GProj(G, X),
      (GLift(G, F, WF).vcomp (groupSchemeActionProductMap G.X i).left).vcomp GProj(G, X))) :
    ∃ ν : Cell(schemeStack (G.X ⊗ Chart(WF, (OnBase F).toBase)).left, GProd(G, X);
        Pseudofunctor.StrongTrans.vcomp
          (ofPresheafHom (AlgSpace.ofScheme.map s₀.left).hom) VLift(m, G, X, WX),
        GLift(G, F, WF).vcomp (groupSchemeActionProductMap G.X i).left),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν GProj(G, X) = α := by
  have key : Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (AlgSpace.ofScheme.map s₀.left).hom)
        VLift(m, G, X, WX) =
      Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (AlgSpace.ofScheme.map (G.X ◁ incl).left).hom)
        GLift(G, X, WX) := by
    have h := vcomp_groupoidChart G WX m (𝟙 _) s₀ hs₀
    rwa [Category.id_comp, Category.id_comp] at h
  exact exists_cell_to_groupProduct (K := schemeStack (G.X ⊗ Chart(WF, (OnBase F).toBase)).left) G _ _
    ((congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k
      (actFst (S := S) (G := G.X) (OnBase X).toBase)) key).trans
        (whiskerLeft_lift_fst G i WF WX incl)) α

/-- Let `V` be étale over `G ×_S W` for a chart `W` of `X` and a split torus `G`, with a second map
`n : V ⟶ W` over the action map `G ×_S X ⟶ X`, with units `u`, and with a section `s₀` over
`G ×_S (F ×_X W)` compatible with the units. The chart `V` of `G ×_S X` gives section pairs over the
projection and over the action map which lie in squares with `G ×_S (F ×_X W)`. -/
theorem exists_groupoid_sectionPairs {S : Scheme.{u}} {G : Grp (Over S)} (hG : IsSplitTorusOver G)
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
    {V : Over S} (m : V ⟶ G.X ⊗ Chart(c.target, (OnBase X).toBase)) [Etale m.left]
    (n : V ⟶ Chart(c.target, (OnBase X).toBase))
    (θ : Cell(schemeStack V.left, (OnBase X).X; sch(n).vcomp c.target.toX,
      sch(m).vcomp (GLift(G, X, c.target).vcomp act)))
    (u : Chart(c.target, (OnBase X).toBase) ⟶ V)
    (hu₁ : u ≫ m = unitSec(G, Chart(c.target, (OnBase X).toBase))) (hu₂ : u ≫ n = 𝟙 _)
    (incl : Chart(c.source, (OnBase F).toBase) ⟶ Chart(c.target, (OnBase X).toBase))
    (hincl : incl.left = c.schemeMap)
    (s₀ : G.X ⊗ Chart(c.source, (OnBase F).toBase) ⟶ V) (hs₀ : s₀ ≫ m = G.X ◁ incl)
    (hs₀u : incl ≫ u = unitSec(G, Chart(c.source, (OnBase F).toBase)) ≫ s₀) :
    ∃ (QF : AlgebraicSpaceEtaleObject GProd(G, F).toSchPseudofunctor)
      (QX : AlgebraicSpaceEtaleObject GProd(G, X).toSchPseudofunctor)
      (eF : QF.V ≅ AlgSpace.ofScheme.obj (G.X ⊗ Chart(c.source, (OnBase F).toBase)).left)
      (eX : QX.V ≅ AlgSpace.ofScheme.obj V.left)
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
          yoneda.map (m ≫ fst G.X Chart(c.target, (OnBase X).toBase)).left))) ∧
      Nonempty (Cell(ofAlgSpace QF.V, schemeStack G.X.left;
        QF.v.vcomp (actFst (S := S) (G := G.X) (OnBase F).toBase),
        ofPresheafHom (eF.hom.hom ≫
          yoneda.map (fst G.X Chart(c.source, (OnBase F).toBase)).left))) ∧
      σ₁.1 = eX.hom ≫ AlgSpace.ofScheme.map
        (m ≫ snd G.X Chart(c.target, (OnBase X).toBase)).left ≫ c.target.chart.inv ∧
      σ₂.1 = eX.hom ≫ AlgSpace.ofScheme.map n.left ≫ c.target.chart.inv ∧
      τ'.1 = eF.hom ≫ AlgSpace.ofScheme.map s₀.left ≫ eX.inv ∧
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
  have hK : IsRepresentableWith (HoldsViaSome @Etale) VLift(m, G, X, c.target) :=
    isRepresentableWith_etale_ofPresheafHom_vcomp m.left GLift(G, X, c.target) hLX
  have hassoc : ∀ {Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom GProd(G, X) Z),
      Pseudofunctor.StrongTrans.vcomp VLift(m, G, X, c.target) q =
        Pseudofunctor.StrongTrans.vcomp sch(m) (GLift(G, X, c.target).vcomp q) := fun q =>
    strongTrans_vcomp_assoc sch(m) GLift(G, X, c.target) q
  refine Nonempty.elim (nonempty_restrict_cell_left m (actionProductLiftOfSchemes_sndIso G c.target
    (fst G.X Vs).left (snd G.X Vs).left ((Over.w _).trans (Over.w _).symm)).symm rfl) fun cp => ?_
  let cX : Cell(schemeStack V.left, schemeStack G.X.left;
      Pseudofunctor.StrongTrans.vcomp VLift(m, G, X, c.target)
        (actFst (S := S) (G := G.X) (OnBase X).toBase),
      ofPresheafHom (yoneda.map (m ≫ fst G.X Vs).left)) :=
    @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (hassoc _) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) sch(m)
      (actionProductLiftOfSchemes_fstIso G c.target (fst G.X Vs).left (snd G.X Vs).left
        ((Over.w _).trans (Over.w _).symm)) ≪≫
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ 
        (ofPresheafHom_yoneda_comp m.left (fst G.X Vs).left)
  have h := exists_sectionPairs_of_scheme_maps hG hF hX hGF hGX hsep
    i.left GProj(G, X) act GProj(G, F) (groupSchemeActionProductMap G.X i).left
    (groupProductProjection_faithful G) (actionProductProjectionCell G i) fix
    (trivialDmStackGroupAction G F).unitMap (trivialDmStackGroupAction G X).unitMap
    (unitProductSquareCell G i) (eqToIso (trivialDmStackGroupAction G X).unitMap_snd) ηa
    hu c.target hAff c.source c.square incl.left hsqr Us
    GLift(G, F, c.source) hLU VLift(m, G, X, c.target) hK (snd G.X Us).left
    (actionProductLiftOfSchemes_sndIso G c.source (fst G.X Us).left (snd G.X Us).left
      ((Over.w _).trans (Over.w _).symm)).symm
    (m ≫ snd G.X Vs).left n.left (cp ≪≫ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (hassoc _)).symm) (θ ≪≫ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (hassoc _)).symm)
    s₀.left (congrArg CommaMorphism.left ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd G.X Vs) hs₀).trans (whiskerLeft_snd G.X incl))) :
        s₀.left ≫ (m ≫ snd G.X Vs).left = (snd G.X Us).left ≫ incl.left) u.left
    (congrArg CommaMorphism.left ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd G.X Vs) hu₁).trans (unitSection_snd G))) :
        u.left ≫ (m ≫ snd G.X Vs).left = 𝟙 _) (congrArg CommaMorphism.left hu₂)
    (exists_unit_lift_groupoid G c.target m u hu₁)
    (exists_whisker_lift_groupoid G i c.source c.target incl m s₀ hs₀)
    (unitSec(G, Us)).left (unitSection_fst_left G) (congrArg CommaMorphism.left (unitSection_snd G)) _ ζ
    incl.left (congrArg CommaMorphism.left hs₀u)
    (actFst (S := S) (G := G.X) (OnBase X).toBase) (actFst (S := S) (G := G.X) (OnBase F).toBase)
    (m ≫ fst G.X Vs).left (fst G.X Us).left cX
    (actionProductLiftOfSchemes_fstIso G c.source _ _ _)
    (fun τ hτ => actionProductLift_sectionPair_bijective G hF hGF c.source hLU τ hτ)
  exact h.2

end HodgeAtoms
