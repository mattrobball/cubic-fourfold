module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise

import HodgeAtoms.Nodes.«def».stack_layer.separated_dm_isom_scheme_finite
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.isom_etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite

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

/-- A map to a stack over the base has the expected structure map at every point, if its composite
with the structure map of the stack is the map given by a map of schemes. -/
theorem str_app_mapObj_of_vcomp_toBase {S P : Scheme.{u}} {Z : StackOver S}
    (τ : StackInGroupoids.Hom (schemeStack P) Z.X) (b : P ⟶ S)
    (hτ : Pseudofunctor.StrongTrans.vcomp τ Z.toBase = ofPresheafHom (yoneda.map b))
    {Q : Scheme.{u}} (q : Q ⟶ P) :
    Z.str ((τ.app ⟨op Q⟩).toFunctor.obj (StacksBridge.mapObj q)) = q ≫ b := by
  have h := congrArg (fun φ => ((φ.app ⟨op Q⟩).toFunctor.obj (StacksBridge.mapObj q)).down.as) hτ
  have h' : (((ofPresheafHom (yoneda.map b)).app ⟨op Q⟩).toFunctor.obj
      (StacksBridge.mapObj q)).down.as = q ≫ b := by
    rw [StacksBridge.mapObj_eq]; rfl
  exact h.trans h'

/-- Isomorphisms between the points of a chart and the points of any scheme over a separated
Deligne-Mumford stack over a field are parametrized by a scheme finite over the product and étale
over that scheme. -/
theorem exists_isomScheme_of_chart {k : Type u} [Field k]
    {Z : StackOver (Spec (CommRingCat.of k))} (hZ : IsDeligneMumford Z.X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (W : SchemeChartEtaleObjectData Z.X.toSchPseudofunctor) (hW : IsAffine W.U)
    (P : Over (Spec (CommRingCat.of k))) (hP : IsAffine P.left)
    (τ : StackInGroupoids.Hom (schemeStack P.left) Z.X)
    (hτ : Pseudofunctor.StrongTrans.vcomp τ Z.toBase = ofPresheafHom (yoneda.map P.hom)) :
    ∃ (V : Over (Spec (CommRingCat.of k))) (m : V ⟶ P) (n : V ⟶ Chart(W, Z.toBase))
      (E : yoneda.obj V.left ≅ StacksBridge.isomPointwise
        (sch(snd P Chart(W, Z.toBase)).vcomp W.toX) (sch(fst P Chart(W, Z.toBase)).vcomp τ)),
      IsAffine V.left ∧ Etale m.left ∧
      E.hom ≫ StacksBridge.isomPointwiseToBase _ _ = yoneda.map (lift m n).left := by
  have ha : (sch(snd P Chart(W, Z.toBase)).vcomp W.toX).vcomp Z.toBase =
      ofPresheafHom (yoneda.map (P ⊗ Chart(W, Z.toBase)).hom) := by
    rw [strongTrans_vcomp_assoc, schemeChartToX_vcomp_toBase, ofPresheafHom_yoneda_comp]
    congr 2
    exact Over.w (snd P Chart(W, Z.toBase))
  have hb : (sch(fst P Chart(W, Z.toBase)).vcomp τ).vcomp Z.toBase =
      ofPresheafHom (yoneda.map (P ⊗ Chart(W, Z.toBase)).hom) := by
    rw [strongTrans_vcomp_assoc, hτ, ofPresheafHom_yoneda_comp]
    congr 2
  obtain ⟨I, f, hfin, e, he⟩ := exists_finite_isomScheme hZ hsep (P ⊗ Chart(W, Z.toBase)).left _ _
    ((str_app_mapObj_of_vcomp_toBase _ _ ha (𝟙 _)).trans
      (str_app_mapObj_of_vcomp_toBase _ _ hb (𝟙 _)).symm)
  have hC : IsAffine (Chart(W, Z.toBase)).left := hW
  have hPC : IsAffine (P ⊗ Chart(W, Z.toBase)).left :=
    inferInstanceAs (IsAffine (pullback P.hom (Chart(W, Z.toBase)).hom))
  have hI : IsAffine I := isAffine_of_isAffineHom f
  let V : Over (Spec (CommRingCat.of k)) := Over.mk (f ≫ (P ⊗ Chart(W, Z.toBase)).hom)
  let j : V ⟶ P ⊗ Chart(W, Z.toBase) := Over.homMk f rfl
  have hj : lift (j ≫ fst _ _) (j ≫ snd _ _) = j := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  refine ⟨V, j ≫ fst _ _, j ≫ snd _ _, e, hI, ?_, ?_⟩
  · refine etale_of_isomPointwise (snd P Chart(W, Z.toBase)).left (fst P Chart(W, Z.toBase)).left
      W.toX τ (chartTargetToX_isRepresentableEtale W) ?_ ?_ e f he
    · intro Q r r' h₁ h₂
      exact pullback.hom_ext h₂ h₁
    · rintro Q n q ⟨i⟩
      have h : n ≫ schemeChartToBase W Z.toBase = q ≫ P.hom := by
        rw [← str_app_mapObj_of_vcomp_toBase W.toX _ (schemeChartToX_vcomp_toBase W Z.toBase) n,
          ← str_app_mapObj_of_vcomp_toBase τ _ hτ q]
        exact Discrete.eq_of_hom ((Z.toBase.app ⟨op Q⟩).toFunctor.map i.hom)
      exact ⟨pullback.lift q n h.symm, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  · rw [hj]
    exact he

/-- Isomorphisms between the points of a chart and their translates are parametrized by an affine
scheme, étale over `G ×_S W`. -/
theorem exists_chart_isomScheme {k : Type u} [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    [IsAffine G.X.left] {X : FppfSliceStack (Spec (CommRingCat.of k))}
    (hX : IsDeligneMumford (OnBase X).X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (act : StackInGroupoids.Hom GProd(G, X) (OnBase X).X)
    (hact : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
      (groupSchemeActionProduct G.X (OnBase X)).toBase)
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor) (hW : IsAffine W.U) :
    ∃ (V : Over (Spec (CommRingCat.of k))) (m : V ⟶ G.X ⊗ Chart(W, (OnBase X).toBase))
      (n : V ⟶ Chart(W, (OnBase X).toBase))
      (E : yoneda.obj V.left ≅ StacksBridge.isomPointwise
        (sch(snd (G.X ⊗ Chart(W, (OnBase X).toBase)) Chart(W, (OnBase X).toBase)).vcomp W.toX)
        (sch(fst (G.X ⊗ Chart(W, (OnBase X).toBase)) Chart(W, (OnBase X).toBase)).vcomp
          (GLift(G, X, W).vcomp act))),
      IsAffine V.left ∧ Etale m.left ∧
      E.hom ≫ StacksBridge.isomPointwiseToBase _ _ = yoneda.map (lift m n).left := by
  have hC : IsAffine (Chart(W, (OnBase X).toBase)).left := hW
  refine exists_isomScheme_of_chart (Z := OnBase X) hX hsep W hW (G.X ⊗ Chart(W, (OnBase X).toBase))
    (inferInstanceAs (IsAffine (pullback G.X.hom (Chart(W, (OnBase X).toBase)).hom)))
    (GLift(G, X, W).vcomp act) ?_
  rw [strongTrans_vcomp_assoc, hact, actionProductLiftOfSchemes_toBase]
  congr 2
  exact Over.w (snd G.X Chart(W, (OnBase X).toBase))

end HodgeAtoms
