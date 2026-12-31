module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.group_product_section_pair
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.group_product_chart_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

/-!
# The étale chart `G ×_S W` of `G ×_S X`

For a chart `W` of `X` the map from `G ×_S W` to `G ×_S X` is an étale chart. The square of the second
projections is Cartesian. Maps to `G ×_S X` are compared on the two factors.
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)
local notation "GProd(" G ", " Y ")" => StackOver.X (groupSchemeActionProduct (Grp.X G) (OnBase Y))
local notation "GProj(" G ", " Y ")" =>
  groupSchemeActionProjectionPseudofunctor (Grp.X G) (OnBase Y)
/-- The map from `G ×_S W` to `G ×_S X`. -/
local notation "GLift(" G ", " X ", " W ")" =>
  actionProductLiftOfSchemes G W (fst (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left
    (snd (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left ((Over.w _).trans (Over.w _).symm)

variable {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}

/-- The group coordinate of a point of the chart `G ×_S W`. -/
theorem actionProductLiftOfSchemes_fst_as
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g : T ⟶ G.X.left) (x : T ⟶ W.U)
    (h : g ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) (B : Scheme.{u}ᵒᵖ)
    (q : B.unop ⟶ T) :
    (((actionProductLiftOfSchemes G W g x h).app ⟨B⟩).toFunctor.obj
      (ULift.up (Discrete.mk q))).fst.down.as = q ≫ g :=
  hom_eq (yoneda.obj G.X.left)
    (((actionProductLiftOfSchemes_fstIso G W g x h).hom.as.app ⟨B⟩).toNatTrans.app
      (ULift.up (Discrete.mk q)))

/-- The point of the base under a point of a chart. -/
theorem schemeChartToBase_point (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    (B : Scheme.{u}ᵒᵖ) (y : B.unop ⟶ W.U) :
    (((OnBase X).toBase.app ⟨B⟩).toFunctor.obj
      ((W.toX.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y)))).down.as =
        y ≫ schemeChartToBase W (OnBase X).toBase :=
  congrArg (fun F : StackInGroupoids.Hom (schemeStack W.U) (schemeStack S) =>
    ((F.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))).down.as)
    (schemeChartToX_vcomp_toBase W (OnBase X).toBase)

/-- For a chart `W` of `X`, the map from `G ×_S W` to `G ×_S X` is étale. -/
theorem actionProductLift_isRepresentableEtale
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor) :
    IsRepresentableWith (HoldsViaSome @Etale) GLift(G, X, W) := by
  let U := Chart(W, (OnBase X).toBase)
  let L : StackInGroupoids.Hom (schemeStack (G.X ⊗ U).left) GProd(G, X) := GLift(G, X, W)
  have hs : HodgeAtoms.schemeStackMap (snd G.X U).left = ofPresheafHom (yoneda.map (snd G.X U).left) :=
    HodgeAtoms.schemeStackMap_def _
  refine isRepresentableWith_etale_of_twoCartesian (𝒱 := (OnBase X).X) (𝒲 := GProd(G, X))
    (snd G.X U).left GProj(G, X) L W.toX (chartTargetToX_isRepresentableEtale W)
    (groupProduct_chart_isTwoCartesian G.X (OnBase X) L (snd G.X U).left W.toX
      (actionProductLiftOfSchemes_sndIso G W (fst G.X U).left (snd G.X U).left _ ≪≫
        eqToIso (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k W.toX) hs.symm)) ?_ ?_)
  · intro B q q' h h'
    exact pullback.hom_ext ((actionProductLiftOfSchemes_fst_as G W _ _ _ B q).symm.trans
      (h.trans (actionProductLiftOfSchemes_fst_as G W _ _ _ B q'))) h'
  · intro B t y h
    have h' := h.trans (schemeChartToBase_point W B y)
    exact ⟨pullback.lift t y h', (actionProductLiftOfSchemes_fst_as G W _ _ _ B _).trans
      (pullback.lift_fst t y h'), pullback.lift_snd t y h'⟩

/-- For a chart `W` of `X`, the section pair of the second projection from `G ×_S W` to `W` is
universal. -/
theorem actionProductLift_sectionPair_bijective (hX : IsDeligneMumford (OnBase X).X)
    (hP : IsDeligneMumford GProd(G, X))
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    (hL : IsRepresentableWith (HoldsViaSome @Etale) GLift(G, X, W))
    (s : (sectionPairPresheaf GProj(G, X) W.object hX hP).obj
      (op ⟨AlgSpace.ofScheme.obj (G.X ⊗ Chart(W, (OnBase X).toBase)).left, GLift(G, X, W), hL⟩))
    (hs : s.1 = AlgSpace.ofScheme.map (snd G.X Chart(W, (OnBase X).toBase)).left ≫ W.chart.inv)
    (Z : AlgebraicSpaceEtaleObject GProd(G, X).toSchPseudofunctor) :
    Function.Bijective (fun a : Z ⟶ ⟨AlgSpace.ofScheme.obj
        (G.X ⊗ Chart(W, (OnBase X).toBase)).left, GLift(G, X, W), hL⟩ =>
      (sectionPairPresheaf GProj(G, X) W.object hX hP).map a.op s) := by
  have he1 : ∀ (B : Scheme.{u}ᵒᵖ) (y : W.object.V.obj.obj B),
      W.chart.inv.hom.app B (W.chart.hom.hom.app B y) = y := fun B y =>
    congrArg (fun k : W.object.V ⟶ W.object.V => k.hom.app B y) W.chart.hom_inv_id
  have he2 : ∀ (B : Scheme.{u}ᵒᵖ) (y : B.unop ⟶ W.U),
      W.chart.hom.hom.app B (W.chart.inv.hom.app B y) = y := fun B y =>
    congrArg (fun k : AlgSpace.ofScheme.obj W.U ⟶ AlgSpace.ofScheme.obj W.U => k.hom.app B y)
      W.chart.inv_hom_id
  have hsa : ∀ (B : Scheme.{u}ᵒᵖ) (q : B.unop ⟶ (G.X ⊗ Chart(W, (OnBase X).toBase)).left),
      s.1.hom.app B q = W.chart.inv.hom.app B
        (q ≫ (snd G.X Chart(W, (OnBase X).toBase)).left) := fun B q =>
    congrArg (fun k : AlgSpace.ofScheme.obj (G.X ⊗ Chart(W, (OnBase X).toBase)).left ⟶
      W.object.V => k.hom.app B q) hs
  refine groupProduct_sectionPair_cartesian G.X (OnBase X) hX hP W.object _ s ?_ ?_ Z
  · intro B q q' h h'
    refine pullback.hom_ext ((actionProductLiftOfSchemes_fst_as G W _ _ _ B q).symm.trans
      (h.trans (actionProductLiftOfSchemes_fst_as G W _ _ _ B q'))) ?_
    exact (he2 B _).symm.trans ((congrArg (W.chart.hom.hom.app B)
      ((hsa B q).symm.trans (h'.trans (hsa B q')))).trans (he2 B _))
  · intro B t y h
    have h1 : t ≫ G.X.hom = W.chart.hom.hom.app B y ≫ schemeChartToBase W (OnBase X).toBase := by
      refine (h.trans ?_).trans (schemeChartToBase_point W B (W.chart.hom.hom.app B y))
      exact (congrArg (fun z => (((OnBase X).toBase.app ⟨B⟩).toFunctor.obj
        ((W.object.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk z)))).down.as) (he1 B y)).symm
    refine ⟨pullback.lift t (W.chart.hom.hom.app B y) h1,
      (actionProductLiftOfSchemes_fst_as G W _ _ _ B _).trans (pullback.lift_fst _ _ h1), ?_⟩
    exact (hsa B _).trans ((congrArg (W.chart.inv.hom.app B) (pullback.lift_snd _ _ h1)).trans
      (he1 B y))

/-- A point of `G ×_S X` has no automorphism over its second coordinate. -/
theorem groupProductProjection_faithful (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((GProj(G, X)).app T).toFunctor.Faithful := by
  refine ⟨fun {a b} f f' h => ?_⟩
  exact CategoricalPullback.hom_ext (Stack.hom_schemeFibre_eq _ _) h

/-- A 2-isomorphism between the second coordinates of two maps to `G ×_S X` with the same group
coordinate lifts to a 2-isomorphism of the maps. -/
theorem exists_cell_to_groupProduct {K : StackInGroupoids.{u}}
    (φ₁ φ₂ : StackInGroupoids.Hom K GProd(G, X))
    (h : φ₁.vcomp (actFst (S := S) (G := G.X) (OnBase X).toBase) =
      φ₂.vcomp (actFst (S := S) (G := G.X) (OnBase X).toBase))
    (α : Cell(K, (OnBase X).X; φ₁.vcomp GProj(G, X), φ₂.vcomp GProj(G, X))) :
    ∃ ν : Cell(K, GProd(G, X); φ₁, φ₂),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν GProj(G, X) = α :=
  ⟨twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase (eqToIso h) α,
    twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
      (eqToIso h) α⟩

end HodgeAtoms
