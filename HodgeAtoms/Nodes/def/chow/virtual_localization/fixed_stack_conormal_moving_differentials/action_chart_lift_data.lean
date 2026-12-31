module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_pastes
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

/-!
# The unit section and the maps of the chart `G ×_S W`

For a chart `W` of `X` with an action of `G`, these are the equalities of maps used for the chart
`G ×_S W` of `G ×_S X`: the unit section is a section of the projection and of the action map, and
the maps to the group factor agree.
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

section Unit

variable {S : Scheme.{u}} (G : Grp (Over S)) {U V : Over S} (f : U ⟶ V)

/-- The unit section is a section of the projection. -/
theorem unitSection_snd : unitSec(G, V) ≫ snd G.X V = 𝟙 V := by
  rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]

private theorem unitSection_fst : unitSec(G, V) ≫ fst G.X V = toUnit V ≫ η[G.X] := by
  rw [Category.assoc, whiskerRight_fst, leftUnitor_inv_fst_assoc]

/-- The unit section is a section of the action map. -/
theorem unitSection_smul (M : ModObj G.X V) : unitSec(G, V) ≫ γ[G.X, V] = 𝟙 V := by
  rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]

/-- The unit section is natural. -/
theorem unitSection_naturality : unitSec(G, U) ≫ G.X ◁ f = f ≫ unitSec(G, V) := by
  rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

/-- The group coordinate of the unit section. -/
theorem unitSection_fst_left :
    (unitSec(G, V)).left ≫ (fst G.X V).left = V.hom ≫ (η[G.X]).left :=
  (congrArg CommaMorphism.left (unitSection_fst G (V := V))).trans
    (congrArg (· ≫ (η[G.X]).left) ((Category.comp_id _).symm.trans (Over.w (toUnit V))))

end Unit

/-- The square of a relative chart, read on the schemes of the charts. -/
theorem chart_square_fst {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) :
    c.source.chart.inv ≫ c.square.1 = AlgSpace.ofScheme.map c.schemeMap ≫ c.target.chart.inv := by
  have h : AlgSpace.ofScheme.map c.schemeMap =
      c.source.chart.inv ≫ c.square.1 ≫ c.target.chart.hom := by
    apply InducedCategory.hom_ext
    exact relativeChartMap_yonedaMap i hF hX c.source c.target c.square
  rw [h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

section Points

/-- A cell from a map `e : U ⟶ V` followed by `m` to `n`, read at the identity of `U`. -/
theorem nonempty_iso_of_precomp_cell {Y : StackInGroupoids.{u}} {U V : Scheme.{u}} (e : U ⟶ V)
    (m : StackInGroupoids.Hom (schemeStack V) Y) (n : StackInGroupoids.Hom (schemeStack U) Y)
    (c : Cell(schemeStack U, Y; (ofPresheafHom (yoneda.map e)).vcomp m, n)) :
    Nonempty ((m.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk e)) ≅
      (n.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))) := by
  let ζ := (m.app ⟨op U⟩).toFunctor.map (eqToHom (congrArg
      (fun m : U ⟶ V => (ULift.up (Discrete.mk m) : (schemeStack V).toSchPseudofunctor.obj ⟨op U⟩))
      (Category.id_comp e).symm)) ≫
    (c.hom.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))
  exact ⟨asIso ζ⟩

/-- A cell from `n` to a map `e : U ⟶ V` followed by `w` and `v`, read at the identity of `U`, with `e`
replaced by an equal map. -/
theorem nonempty_iso_of_cell_congr {X Y : StackInGroupoids.{u}} {U V : Scheme.{u}}
    (w : StackInGroupoids.Hom (schemeStack V) X) (v : StackInGroupoids.Hom X Y)
    (n : StackInGroupoids.Hom (schemeStack U) Y) {e e' : U ⟶ V} (he : e = e')
    (c : Cell(schemeStack U, Y; n,
      ((ofPresheafHom (yoneda.map e)).vcomp w).vcomp v)) :
    Nonempty ((n.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) ≅
      (v.app ⟨op U⟩).toFunctor.obj
        ((((ofPresheafHom (yoneda.map e')).vcomp w).app ⟨op U⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 U))))) := by
  subst he
  exact ⟨asIso ((c.hom.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U))))⟩

end Points

section Lifts

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- The map from `G ×_S W` to `G ×_S X`. -/
local notation "GLift(" G ", " X ", " W ")" =>
  actionProductLiftOfSchemes G W (fst (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left
    (snd (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left ((Over.w _).trans (Over.w _).symm)

/-- The unit section of `G ×_S W` and the unit map of `G ×_S X` have the same group coordinate. -/
theorem unitSection_lift_fst {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor) :
    (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (W.chart.hom ≫ AlgSpace.ofScheme.map
        (unitSec(G, Chart(W, (OnBase X).toBase))).left).hom) GLift(G, X, W)).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase) =
      (W.object.v.vcomp (trivialDmStackGroupAction G X).unitMap).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase) := by
  let Vs : Over S := Chart(W, (OnBase X).toBase)
  apply strongTrans_eq_of_pt
  intro B q
  let y : B ⟶ W.U := W.chart.hom.hom.app (op B) q.down.as
  have hy : W.chart.inv.hom.app (op B) y = q.down.as :=
    congrArg (fun m : W.object.V ⟶ W.object.V => m.hom.app (op B) q.down.as)
      W.chart.hom_inv_id
  have h₁ := actionProductLiftOfSchemes_fst_as G W (fst G.X Vs).left (snd G.X Vs).left
    ((Over.w _).trans (Over.w _).symm) (op B) (y ≫ (unitSec(G, Vs)).left)
  have h₂ := congrArg (fun m : StackInGroupoids.Hom (OnBase X).X (schemeStack G.X.left) =>
      ((m.app ⟨op B⟩).toFunctor.obj ((W.toX.app ⟨op B⟩).toFunctor.obj
        (ULift.up (Discrete.mk y)))).down.as) (trivialDmStackGroupAction G X).unitMap_fst
  have h₃ := schemeChartToBase_point W (op B) y
  have h₄ := congrArg (fun z : W.object.V.obj.obj (op B) =>
      (((((trivialDmStackGroupAction G X).unitMap.vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase)).app ⟨op B⟩).toFunctor.obj
          ((W.object.v.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk z)))).down.as)) hy
  refine h₁.trans (Eq.trans ?_ (h₂.symm.trans h₄))
  refine Eq.trans ?_ (congrArg (· ≫ (η[G.X]).left) h₃.symm)
  rw [Category.assoc, Category.assoc, unitSection_fst_left]
  rfl

/-- The map `G ×_S W' ⟶ G ×_S W` of a map of charts and the map `G ×_S F ⟶ G ×_S X` have the same group
coordinate. -/
theorem whiskerLeft_lift_fst {F X : FppfSliceStack S} (i : StackOver.Hom (OnBase F) (OnBase X))
    (WF : SchemeChartEtaleObjectData (OnBase F).X.toSchPseudofunctor)
    (WX : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    (incl : Chart(WF, (OnBase F).toBase) ⟶ Chart(WX, (OnBase X).toBase)) :
    (Pseudofunctor.StrongTrans.vcomp
        (ofPresheafHom (AlgSpace.ofScheme.map (G.X ◁ incl).left).hom) GLift(G, X, WX)).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase) =
      (GLift(G, F, WF).vcomp (groupSchemeActionProductMap G.X i).left).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase) := by
  let Us : Over S := Chart(WF, (OnBase F).toBase)
  let Vs : Over S := Chart(WX, (OnBase X).toBase)
  let LU := GLift(G, F, WF)
  apply strongTrans_eq_of_pt
  intro B q
  have h₁ := actionProductLiftOfSchemes_fst_as G WX (fst G.X Vs).left (snd G.X Vs).left
    ((Over.w _).trans (Over.w _).symm) (op B) (q.down.as ≫ (G.X ◁ incl).left)
  have h₂ := actionProductLiftOfSchemes_fst_as G WF (fst G.X Us).left (snd G.X Us).left
    ((Over.w _).trans (Over.w _).symm) (op B) q.down.as
  have h₃ := congrArg (fun m : StackInGroupoids.Hom GProd(G, F) (schemeStack G.X.left) =>
      ((m.app ⟨op B⟩).toFunctor.obj ((LU.app ⟨op B⟩).toFunctor.obj q)).down.as)
    (groupSchemeActionProductMap_projections G.X i).1
  refine h₁.trans (Eq.trans ?_ (h₂.symm.trans h₃.symm))
  rw [Category.assoc]
  exact congrArg (q.down.as ≫ ·) (congrArg CommaMorphism.left (whiskerLeft_fst G.X incl))

/-- The value of the chart `G ×_S W` at the unit section is the unit map at the chart `W`. -/
theorem nonempty_unitSection_point {F : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase F).X.toSchPseudofunctor) :
    Nonempty ((GLift(G, F, W).app ⟨op W.U⟩).toFunctor.obj
        (ULift.up (Discrete.mk (unitSec(G, Chart(W, (OnBase F).toBase))).left)) ≅
      ((trivialDmStackGroupAction G F).unitMap.app ⟨op W.U⟩).toFunctor.obj
        ((((ofPresheafHom (yoneda.map (𝟙 W.U))).vcomp W.toX).app ⟨op W.U⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 W.U))))) := by
  let Us : Over S := Chart(W, (OnBase F).toBase)
  let e : W.U ⟶ (G.X ⊗ Us).left := (unitSec(G, Us)).left
  have he₂ : e ≫ (snd G.X Us).left = 𝟙 W.U := congrArg CommaMorphism.left (unitSection_snd G)
  have he₁ : e ≫ (fst G.X Us).left = Us.hom ≫ (η[G.X]).left := unitSection_fst_left G
  have h₁ := nonempty_iso_of_precomp_cell e GLift(G, F, W) _
    (actionProductLiftOfSchemes_precomp G W e (fst G.X Us).left (snd G.X Us).left
      ((Over.w _).trans (Over.w _).symm))
  have h₂ := nonempty_iso_of_cell_congr W.toX (trivialDmStackGroupAction G F).unitMap _ he₂
    (actionProductLiftOfSchemes_unit G W (e ≫ (fst G.X Us).left) (e ≫ (snd G.X Us).left) (by
      rw [Category.assoc, Category.assoc]
      exact congrArg (e ≫ ·) ((Over.w _).trans (Over.w _).symm)) (by
      rw [he₁, he₂, Category.id_comp]; rfl))
  exact h₁.elim fun i₁ => h₂.elim fun i₂ => ⟨i₁ ≪≫ i₂⟩

end Lifts

end HodgeAtoms
