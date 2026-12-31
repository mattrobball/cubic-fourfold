module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.etale_stack_hom_lift
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_pastes
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child3
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Composition of scheme-stack morphisms induced by scheme morphisms is strictly functorial. -/
theorem ofPresheafHom_yoneda_comp {T₁ T₂ T₃ : Scheme.{u}} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    (ofPresheafHom (yoneda.map f)).vcomp (ofPresheafHom (yoneda.map g)) =
      ofPresheafHom (yoneda.map (f ≫ g)) := by
  apply strongTrans_eq_of_pt
  intro T x
  change (x.down.as ≫ f) ≫ g = x.down.as ≫ (f ≫ g)
  rw [Category.assoc]

/-- The composite of a scheme chart `A.toX` with a morphism to `schemeStack S` is strictly the
scheme-stack morphism induced by `schemeChartToBase A toBase`. -/
theorem schemeChartToX_vcomp_toBase {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (A : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (toBase : StackInGroupoids.Hom X (schemeStack S)) :
    A.toX.vcomp toBase = ofPresheafHom (yoneda.map (schemeChartToBase A toBase)) := by
  apply strongTrans_eq_of_pt
  intro T x
  have h1 : yoneda.map (schemeChartToBase A toBase) =
      homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj S) (A.toX.vcomp toBase) := by
    unfold schemeChartToBase
    exact yoneda.map_preimage _
  have h2 := congrArg (fun (φ : yoneda.obj A.U ⟶ yoneda.obj S) => φ.app (op T) x.down.as) h1
  exact h2.symm

/-- Two scheme morphisms `f, g : T ⟶ S` whose induced stack morphisms are connected by a 2-cell
are equal. -/
theorem scheme_hom_eq_of_stack_cell {T S : Scheme.{u}} {f g : T ⟶ S}
    (α : Cell(schemeStack T, schemeStack S;
      ofPresheafHom (yoneda.map f), ofPresheafHom (yoneda.map g))) :
    f = g := by
  have h := hom_eq (yoneda.obj S)
    ((α.hom.as.app (.mk (op T))).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))))
  change 𝟙 T ≫ f = 𝟙 T ≫ g at h
  simpa using h

/-- If a morphism `a : T ⟶ A.U` lifts a stack morphism `y : schemeStack T ⟶ X` along `A.toX`
up to a 2-cell, and `y.vcomp toBase = ofPresheafHom (yoneda.map b)`, then
`a ≫ schemeChartToBase A toBase = b`. -/
theorem schemeChart_comp_toBase_eq_of_cell {X : StackInGroupoids.{u}} {S T : Scheme.{u}}
    (A : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (toBase : StackInGroupoids.Hom X (schemeStack S))
    (a : T ⟶ A.U) (b : T ⟶ S) (y : StackInGroupoids.Hom (schemeStack T) X)
    (β : Cell(schemeStack T, X; (ofPresheafHom (yoneda.map a)).vcomp A.toX, y))
    (hy : y.vcomp toBase = ofPresheafHom (yoneda.map b)) :
    a ≫ schemeChartToBase A toBase = b := by
  have hL : ((ofPresheafHom (yoneda.map a)).vcomp A.toX).vcomp toBase =
      ofPresheafHom (yoneda.map (a ≫ schemeChartToBase A toBase)) := by
    rw [strongTrans_vcomp_assoc, schemeChartToX_vcomp_toBase, ofPresheafHom_yoneda_comp]
  let α : Cell(schemeStack T, schemeStack S;
      ofPresheafHom (yoneda.map (a ≫ schemeChartToBase A toBase)),
      ofPresheafHom (yoneda.map b)) :=
    eqToIso hL.symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β toBase ≪≫
    eqToIso hy
  exact scheme_hom_eq_of_stack_cell α

/-- The map `A.toX : schemeStack A.U ⟶ X` of a scheme chart object is representable étale. -/
theorem chartTargetToX_isRepresentableEtale {X : StackInGroupoids.{u}}
    (A : SchemeChartEtaleObjectData X.toSchPseudofunctor) :
    IsRepresentableWith (HoldsViaSome @Etale) A.toX :=
  compositionRepresentableEtale (ofPresheafHom A.chart.inv.hom) A.object.v
    ((isEtaleSpaceHom_iff A.chart.inv).1 (iso_isEtaleSpaceHom A.chart.symm))
    A.object.isEtale

/-- The 2-cell `(ofPresheafHom (yoneda.map c.schemeMap)).vcomp c.target.toX ≅ c.source.toX.vcomp f`
underlying a `RelativeDifferentialChart`. -/
def chartSquareCell {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)) :
    Cell(schemeStack c.source.U, Y;
      (ofPresheafHom (yoneda.map c.schemeMap)).vcomp c.target.toX,
      c.source.toX.vcomp f) := by
  let U_F := c.source.U
  let E := Pseudofunctor.yonedaEquiv.{u + 1} Y.toSchPseudofunctor U_F
  let y₀ : (ofAlgSpace c.source.object.V).toSchPseudofunctor.obj (.mk (op U_F)) :=
    ULift.up (Discrete.mk (c.source.chart.inv.hom.app (op U_F) (𝟙 U_F)))
  have hEq : ((ofPresheafHom c.target.chart.inv.hom).app (.mk (op U_F))).toFunctor.obj
      (((ofPresheafHom (yoneda.map c.schemeMap)).app (.mk (op U_F))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 U_F)))) =
      ((ofPresheafHom c.square.1.hom).app (.mk (op U_F))).toFunctor.obj y₀ := by
    apply ULift.ext; apply Discrete.ext
    have hmap := relativeChartMap_yonedaMap f hX hY c.source c.target c.square
    have happ := congrArg (fun (φ : yoneda.obj U_F ⟶ yoneda.obj c.target.U) =>
      c.target.chart.inv.hom.app (op U_F) (φ.app (op U_F) (𝟙 U_F))) hmap
    have hinv : ∀ z : c.target.object.V.obj.obj (op U_F),
        c.target.chart.inv.hom.app (op U_F) (c.target.chart.hom.hom.app (op U_F) z) = z := by
      intro z
      have h := congrArg (fun (φ : c.target.object.V ⟶ c.target.object.V) =>
        φ.hom.app (op U_F) z) c.target.chart.hom_inv_id
      exact h
    change c.target.chart.inv.hom.app (op U_F) ((yoneda.map c.schemeMap).app (op U_F) (𝟙 U_F)) = _
    rw [happ]
    exact hinv _
  let ptIso : E.functor.obj ((ofPresheafHom (yoneda.map c.schemeMap)).vcomp c.target.toX) ≅
      E.functor.obj (c.source.toX.vcomp f) :=
    (c.target.object.v.app (.mk (op U_F))).toFunctor.mapIso (eqToIso hEq) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c.square.2 (.mk (op U_F)))).app y₀
  exact E.functor.preimageIso ptIso

/-- The scheme map of a `RelativeDifferentialChart` commutes with `schemeChartToBase` over `S`. -/
theorem chartSchemeMap_comp_toBase {S : Scheme.{u}} {F X : StackInGroupoids.{u}}
    {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
    {toBaseX : StackInGroupoids.Hom X (schemeStack S)}
    {i : StackInGroupoids.Hom F X} (hi : i.vcomp toBaseX = toBaseF)
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) :
    c.schemeMap ≫ schemeChartToBase c.target toBaseX = schemeChartToBase c.source toBaseF :=
  schemeChart_comp_toBase_eq_of_cell c.target toBaseX c.schemeMap
    (schemeChartToBase c.source toBaseF) (c.source.toX.vcomp i) (chartSquareCell c) (by
      rw [strongTrans_vcomp_assoc, hi, schemeChartToX_vcomp_toBase])

/-- Given `g : T ⟶ G.X.left` and `x : T ⟶ W.U` agreeing over `S`, the induced stack morphism
`schemeStack T ⟶ (groupSchemeActionProduct G.X (OnBase X)).X`. -/
def actionProductLiftOfSchemes {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g : T ⟶ G.X.left) (x : T ⟶ W.U)
    (h : g ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    StackInGroupoids.Hom (schemeStack T) (groupSchemeActionProduct G.X (OnBase X)).X :=
  twoFibreProductLift.{u, u + 1} (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
    (ofPresheafHom (yoneda.map g))
    ((ofPresheafHom (yoneda.map x)).vcomp W.toX)
    (eqToIso (by
      change (ofPresheafHom (yoneda.map g)).vcomp (ofPresheafHom (yoneda.map G.X.hom)) =
        ((ofPresheafHom (yoneda.map x)).vcomp W.toX).vcomp (OnBase X).toBase
      rw [ofPresheafHom_yoneda_comp, strongTrans_vcomp_assoc, schemeChartToX_vcomp_toBase,
        ofPresheafHom_yoneda_comp, h]))

/-- First projection of `actionProductLiftOfSchemes`. -/
def actionProductLiftOfSchemes_fstIso {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g : T ⟶ G.X.left) (x : T ⟶ W.U)
    (h : g ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    Cell(schemeStack T, schemeStack G.X.left;
      (actionProductLiftOfSchemes G W g x h).vcomp (actFst (S := S) (G := G.X) (OnBase X).toBase),
      ofPresheafHom (yoneda.map g)) :=
  twoFibreProductLift_fstIso.{u, u + 1} (groupToBase (S := S) (G := G.X)) (OnBase X).toBase _ _ _

/-- Second projection of `actionProductLiftOfSchemes`. -/
def actionProductLiftOfSchemes_sndIso {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g : T ⟶ G.X.left) (x : T ⟶ W.U)
    (h : g ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    Cell(schemeStack T, (OnBase X).X;
      (actionProductLiftOfSchemes G W g x h).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)),
      (ofPresheafHom (yoneda.map x)).vcomp W.toX) :=
  twoFibreProductLift_sndIso.{u, u + 1} (groupToBase (S := S) (G := G.X)) (OnBase X).toBase _ _ _

/-- Base morphism of `actionProductLiftOfSchemes`. -/
theorem actionProductLiftOfSchemes_toBase {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g : T ⟶ G.X.left) (x : T ⟶ W.U)
    (h : g ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    (actionProductLiftOfSchemes G W g x h).vcomp (groupSchemeActionProduct G.X (OnBase X)).toBase =
      ofPresheafHom (yoneda.map (x ≫ schemeChartToBase W (OnBase X).toBase)) := by
  apply strongTrans_eq_of_pt
  intro V k
  have h1 : (((actionProductLiftOfSchemes G W g x h).app (.mk (op V))).toFunctor.obj k).snd =
      (((ofPresheafHom (yoneda.map x)).vcomp W.toX).app (.mk (op V))).toFunctor.obj k :=
    twoFibreProductLift_app_obj_snd.{u, u + 1} (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
      _ _ _ (.mk (op V)) k
  change pt (yoneda.obj S) (((OnBase X).toBase.app (.mk (op V))).toFunctor.obj
      ((((actionProductLiftOfSchemes G W g x h).app (.mk (op V))).toFunctor.obj k).snd)) = _
  rw [h1]
  have h2 : ((ofPresheafHom (yoneda.map x)).vcomp W.toX).vcomp (OnBase X).toBase =
      ofPresheafHom (yoneda.map (x ≫ schemeChartToBase W (OnBase X).toBase)) := by
    rw [strongTrans_vcomp_assoc, schemeChartToX_vcomp_toBase, ofPresheafHom_yoneda_comp]
  exact congrArg (fun (φ : StackInGroupoids.Hom (schemeStack T) (schemeStack S)) =>
    pt (yoneda.obj S) ((φ.app (.mk (op V))).toFunctor.obj k)) h2

/-- Precomposition of `actionProductLiftOfSchemes` with a scheme morphism `k : T' ⟶ T`. -/
def actionProductLiftOfSchemes_precomp {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T' T : Scheme.{u}} (k : T' ⟶ T) (g : T ⟶ G.X.left) (x : T ⟶ W.U)
    (h : g ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    Cell(schemeStack T', (groupSchemeActionProduct G.X (OnBase X)).X;
      (ofPresheafHom (yoneda.map k)).vcomp (actionProductLiftOfSchemes G W g x h),
      actionProductLiftOfSchemes G W (k ≫ g) (k ≫ x) (by rw [Category.assoc, h, Category.assoc])) := by
  have hk : (k ≫ g) ≫ G.X.hom = (k ≫ x) ≫ schemeChartToBase W (OnBase X).toBase := by
    rw [Category.assoc, h, Category.assoc]
  have h1 : ((ofPresheafHom (yoneda.map k)).vcomp (actionProductLiftOfSchemes G W g x h)).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase) =
      (ofPresheafHom (yoneda.map k)).vcomp
        ((actionProductLiftOfSchemes G W g x h).vcomp (actFst (S := S) (G := G.X) (OnBase X).toBase)) :=
    strongTrans_vcomp_assoc _ _ _
  have h2 : ((ofPresheafHom (yoneda.map k)).vcomp (actionProductLiftOfSchemes G W g x h)).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      (ofPresheafHom (yoneda.map k)).vcomp
        ((actionProductLiftOfSchemes G W g x h).vcomp
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))) :=
    strongTrans_vcomp_assoc _ _ _
  have h3 : (ofPresheafHom (yoneda.map k)).vcomp ((ofPresheafHom (yoneda.map x)).vcomp W.toX) =
      (ofPresheafHom (yoneda.map (k ≫ x))).vcomp W.toX := by
    rw [← strongTrans_vcomp_assoc, ofPresheafHom_yoneda_comp]
  let kHom : StackInGroupoids.Hom (schemeStack T') (schemeStack T) :=
    ofPresheafHom (yoneda.map k)
  let α₁ : Cell(schemeStack T', schemeStack G.X.left;
      (kHom.vcomp (actionProductLiftOfSchemes G W g x h)).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase),
      (actionProductLiftOfSchemes G W (k ≫ g) (k ≫ x) hk).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase)) :=
    eqToIso h1 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) kHom
        (actionProductLiftOfSchemes_fstIso G W g x h) ≪≫
      eqToIso (ofPresheafHom_yoneda_comp k g) ≪≫
      (actionProductLiftOfSchemes_fstIso G W (k ≫ g) (k ≫ x) hk).symm
  let α₂ : Cell(schemeStack T', (OnBase X).X;
      (kHom.vcomp (actionProductLiftOfSchemes G W g x h)).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)),
      (actionProductLiftOfSchemes G W (k ≫ g) (k ≫ x) hk).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))) :=
    eqToIso h2 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) kHom
        (actionProductLiftOfSchemes_sndIso G W g x h) ≪≫
      eqToIso h3 ≪≫
      (actionProductLiftOfSchemes_sndIso G W (k ≫ g) (k ≫ x) hk).symm
  exact twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase α₁ α₂

/-- When `g` is the unit section over `x`, `actionProductLiftOfSchemes` is isomorphic to
`((ofPresheafHom (yoneda.map x)).vcomp W.toX).vcomp unitMap`. -/
def actionProductLiftOfSchemes_unit {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g : T ⟶ G.X.left) (x : T ⟶ W.U)
    (h : g ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase)
    (hg : g = x ≫ schemeChartToBase W (OnBase X).toBase ≫ (η[G.X]).left) :
    Cell(schemeStack T, (groupSchemeActionProduct G.X (OnBase X)).X;
      actionProductLiftOfSchemes G W g x h,
      ((ofPresheafHom (yoneda.map x)).vcomp W.toX).vcomp
        (trivialDmStackGroupAction G X).unitMap) := by
  have hFst : ofPresheafHom (yoneda.map g) =
      (((ofPresheafHom (yoneda.map x)).vcomp W.toX).vcomp
        (trivialDmStackGroupAction G X).unitMap).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase) := by
    rw [hg, strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).unitMap_fst,
      ← strongTrans_vcomp_assoc, strongTrans_vcomp_assoc (ofPresheafHom _),
      schemeChartToX_vcomp_toBase, ofPresheafHom_yoneda_comp]
    change _ = (ofPresheafHom (yoneda.map _)).vcomp (ofPresheafHom (yoneda.map (η[G.X]).left))
    rw [ofPresheafHom_yoneda_comp, Category.assoc]
  have hSnd : (((ofPresheafHom (yoneda.map x)).vcomp W.toX).vcomp
        (trivialDmStackGroupAction G X).unitMap).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      ((ofPresheafHom (yoneda.map x)).vcomp W.toX).vcomp
        (Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor) := by
    rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).unitMap_snd]
  exact twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
    (actionProductLiftOfSchemes_fstIso G W g x h ≪≫ eqToIso hFst)
    (actionProductLiftOfSchemes_sndIso G W g x h ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor _).symm ≪≫ eqToIso hSnd.symm)

/-- Compatibility of `actionProductLiftOfSchemes` with `(groupSchemeActionProductMap G.X i).left`
across a `RelativeDifferentialChart`. -/
def actionProductLiftOfSchemes_map {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    {hF : IsDeligneMumford (OnBase F).X} {hX : IsDeligneMumford (OnBase X).X}
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX))
    {T : Scheme.{u}} (g : T ⟶ G.X.left) (xF : T ⟶ c.source.U)
    (h : g ≫ G.X.hom = xF ≫ schemeChartToBase c.source (OnBase F).toBase) :
    Cell(schemeStack T, (groupSchemeActionProduct G.X (OnBase X)).X;
      (actionProductLiftOfSchemes G c.source g xF h).vcomp
        (groupSchemeActionProductMap G.X i).left,
      actionProductLiftOfSchemes G c.target g (xF ≫ c.schemeMap) (by
        rw [h, Category.assoc,
          chartSchemeMap_comp_toBase (toBaseF := (OnBase F).toBase) (toBaseX := (OnBase X).toBase)
            i.w c])) := by
  have hTgt : g ≫ G.X.hom = (xF ≫ c.schemeMap) ≫ schemeChartToBase c.target (OnBase X).toBase := by
    rw [h, Category.assoc,
      chartSchemeMap_comp_toBase (toBaseF := (OnBase F).toBase) (toBaseX := (OnBase X).toBase)
        i.w c]
  have h1 : ((actionProductLiftOfSchemes G c.source g xF h).vcomp
        (groupSchemeActionProductMap G.X i).left).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase) =
      (actionProductLiftOfSchemes G c.source g xF h).vcomp
        (actFst (S := S) (G := G.X) (OnBase F).toBase) := by
    rw [strongTrans_vcomp_assoc]
    exact congrArg (Pseudofunctor.StrongTrans.vcomp (actionProductLiftOfSchemes G c.source g xF h))
      (groupSchemeActionProductMap_projections G.X i).1
  have h2 : ((actionProductLiftOfSchemes G c.source g xF h).vcomp
        (groupSchemeActionProductMap G.X i).left).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      ((actionProductLiftOfSchemes G c.source g xF h).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).vcomp i.left := by
    rw [strongTrans_vcomp_assoc]
    exact (congrArg (Pseudofunctor.StrongTrans.vcomp (actionProductLiftOfSchemes G c.source g xF h))
      (groupSchemeActionProductMap_projections G.X i).2).trans (strongTrans_vcomp_assoc _ _ _).symm
  have h3 : ((ofPresheafHom (yoneda.map xF)).vcomp c.source.toX).vcomp i.left =
      (ofPresheafHom (yoneda.map xF)).vcomp (c.source.toX.vcomp i.left) :=
    strongTrans_vcomp_assoc _ _ _
  have h4 : (ofPresheafHom (yoneda.map xF)).vcomp
        ((ofPresheafHom (yoneda.map c.schemeMap)).vcomp c.target.toX) =
      (ofPresheafHom (yoneda.map (xF ≫ c.schemeMap))).vcomp c.target.toX := by
    rw [← strongTrans_vcomp_assoc, ofPresheafHom_yoneda_comp]
  exact twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
    (eqToIso h1 ≪≫
      actionProductLiftOfSchemes_fstIso G c.source g xF h ≪≫
      (actionProductLiftOfSchemes_fstIso G c.target g (xF ≫ c.schemeMap) hTgt).symm)
    (eqToIso h2 ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (actionProductLiftOfSchemes_sndIso G c.source g xF h) i.left ≪≫
      eqToIso h3 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (ofPresheafHom (yoneda.map xF)) (chartSquareCell c).symm ≪≫
      eqToIso h4 ≪≫
      (actionProductLiftOfSchemes_sndIso G c.target g (xF ≫ c.schemeMap) hTgt).symm)

/-- The canonical morphism `T ⟶ (G.X ⊗ G.X).left` in `Over S` from two maps `g₁, g₂ : T ⟶ G.X.left`
with `g₁ ≫ G.X.hom = g₂ ≫ G.X.hom`. -/
def pairOverLeft {S : Scheme.{u}} (G : Grp (Over S)) {T : Scheme.{u}}
    (g₁ g₂ : T ⟶ G.X.left) (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom) :
    T ⟶ (G.X ⊗ G.X).left :=
  (CartesianMonoidalCategory.lift (T := Over.mk (g₁ ≫ G.X.hom))
    (Over.homMk g₁ rfl : Over.mk (g₁ ≫ G.X.hom) ⟶ G.X)
    (Over.homMk g₂ hg.symm : Over.mk (g₁ ≫ G.X.hom) ⟶ G.X)).left

private lemma pairOverLeft_fst {S : Scheme.{u}} (G : Grp (Over S)) {T : Scheme.{u}}
    (g₁ g₂ : T ⟶ G.X.left) (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom) :
    pairOverLeft G g₁ g₂ hg ≫ (fst G.X G.X).left = g₁ := by
  rw [pairOverLeft, ← Over.comp_left, lift_fst]
  rfl

private lemma pairOverLeft_snd {S : Scheme.{u}} (G : Grp (Over S)) {T : Scheme.{u}}
    (g₁ g₂ : T ⟶ G.X.left) (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom) :
    pairOverLeft G g₁ g₂ hg ≫ (snd G.X G.X).left = g₂ := by
  rw [pairOverLeft, ← Over.comp_left, lift_snd]
  rfl

private lemma pairOverLeft_mul {S : Scheme.{u}} (G : Grp (Over S)) {T : Scheme.{u}}
    (g₁ g₂ : T ⟶ G.X.left) (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom) :
    pairOverLeft G g₁ g₂ hg ≫ (μ[G.X]).left = pullback.lift g₁ g₂ hg ≫ (μ[G.X]).left := by
  unfold pairOverLeft
  rw [Over.lift_left]
  rfl

/-- Given `g₁, g₂ : T ⟶ G.X.left` and `x : T ⟶ W.U` agreeing over `S`, the induced stack morphism
`schemeStack T ⟶ tripDom (G := G.X) (OnBase X).toBase`. -/
def tripDomLiftOfSchemes {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (x : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    StackInGroupoids.Hom (schemeStack T) (tripDom (S := S) (G := G.X) (OnBase X).toBase) :=
  twoFibreProductLift.{u, u + 1} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase
    ((ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
      (trivialDmStackGroupAction G X).schemeProdCompare)
    ((ofPresheafHom (yoneda.map x)).vcomp W.toX)
    (eqToIso (by
      change ((ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
        (trivialDmStackGroupAction G X).schemeProdCompare).vcomp
        ((gSqFst (S := S) (G := G.X)).vcomp (groupToBase (S := S) (G := G.X))) =
        ((ofPresheafHom (yoneda.map x)).vcomp W.toX).vcomp (OnBase X).toBase
      rw [strongTrans_vcomp_assoc (ofPresheafHom (yoneda.map x)), schemeChartToX_vcomp_toBase,
        ofPresheafHom_yoneda_comp]
      rw [strongTrans_vcomp_assoc,
        ← strongTrans_vcomp_assoc (trivialDmStackGroupAction G X).schemeProdCompare,
        (trivialDmStackGroupAction G X).schemeProdCompare_fst, ← strongTrans_vcomp_assoc]
      change ((ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
        (ofPresheafHom (yoneda.map (fst G.X G.X).left))).vcomp
        (ofPresheafHom (yoneda.map G.X.hom)) = _
      rw [ofPresheafHom_yoneda_comp, ofPresheafHom_yoneda_comp, pairOverLeft_fst, hx]))

/-- First projection of `tripDomLiftOfSchemes`. -/
def tripDomLiftOfSchemes_fstIso {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (x : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    Cell(schemeStack T, gSq (S := S) (G := G.X);
      (tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp (tripFst (S := S) (G := G.X) (OnBase X).toBase),
      (ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
        (trivialDmStackGroupAction G X).schemeProdCompare) :=
  twoFibreProductLift_fstIso.{u, u + 1} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase _ _ _

/-- Second projection of `tripDomLiftOfSchemes`. -/
def tripDomLiftOfSchemes_sndIso {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (x : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    Cell(schemeStack T, (OnBase X).X;
      (tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase),
      (ofPresheafHom (yoneda.map x)).vcomp W.toX) :=
  twoFibreProductLift_sndIso.{u, u + 1} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase _ _ _

/-- Composing `tripDomLiftOfSchemes` with `mulWhisker` yields `actionProductLiftOfSchemes` on
`pullback.lift g₁ g₂ hg ≫ (μ[G.X]).left`. -/
def tripDomLiftOfSchemes_mulWhisker {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (x : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    Cell(schemeStack T, (groupSchemeActionProduct G.X (OnBase X)).X;
      (tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (trivialDmStackGroupAction G X).mulWhisker,
      actionProductLiftOfSchemes G W (pullback.lift g₁ g₂ hg ≫ (μ[G.X]).left) x (by
        rw [← pairOverLeft_mul G g₁ g₂ hg, Category.assoc, Over.w (μ[G.X])]
        change pairOverLeft G g₁ g₂ hg ≫ (fst G.X G.X).left ≫ G.X.hom = _
        rw [← Category.assoc, pairOverLeft_fst, hx])) := by
  have hMulOver : (pullback.lift g₁ g₂ hg ≫ (μ[G.X]).left) ≫ G.X.hom =
      x ≫ schemeChartToBase W (OnBase X).toBase := by
    rw [← pairOverLeft_mul G g₁ g₂ hg, Category.assoc, Over.w (μ[G.X])]
    change pairOverLeft G g₁ g₂ hg ≫ (fst G.X G.X).left ≫ G.X.hom = _
    rw [← Category.assoc, pairOverLeft_fst, hx]
  have h1 : ((tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (trivialDmStackGroupAction G X).mulWhisker).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase) =
      ((tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (tripFst (S := S) (G := G.X) (OnBase X).toBase)).vcomp
        (trivialDmStackGroupAction G X).mulStack := by
    rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).mulWhisker_fst,
      ← strongTrans_vcomp_assoc]
  have h2 : ((ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
        (trivialDmStackGroupAction G X).schemeProdCompare).vcomp
        (trivialDmStackGroupAction G X).mulStack =
      ofPresheafHom (yoneda.map (pullback.lift g₁ g₂ hg ≫ (μ[G.X]).left)) := by
    rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).mulStack_eq_monoidal]
    change (ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
      (ofPresheafHom (yoneda.map (μ[G.X]).left)) = _
    rw [ofPresheafHom_yoneda_comp, pairOverLeft_mul]
  have h3 : ((tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (trivialDmStackGroupAction G X).mulWhisker).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      (tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase) := by
    rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).mulWhisker_snd]
  exact twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
    (eqToIso h1 ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_fstIso G W g₁ g₂ x hg hx)
        (trivialDmStackGroupAction G X).mulStack ≪≫
      eqToIso h2 ≪≫
      (actionProductLiftOfSchemes_fstIso G W _ x hMulOver).symm)
    (eqToIso h3 ≪≫
      tripDomLiftOfSchemes_sndIso G W g₁ g₂ x hg hx ≪≫
      (actionProductLiftOfSchemes_sndIso G W _ x hMulOver).symm)

/-- Composing `tripDomLiftOfSchemes` with `faceDrop` yields `actionProductLiftOfSchemes` on `g₂`. -/
def tripDomLiftOfSchemes_faceDrop {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (x : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    Cell(schemeStack T, (groupSchemeActionProduct G.X (OnBase X)).X;
      (tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (trivialDmStackGroupAction G X).faceDrop,
      actionProductLiftOfSchemes G W g₂ x (hg.symm.trans hx)) := by
  have h1 : ((tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (trivialDmStackGroupAction G X).faceDrop).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase) =
      ((tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (tripFst (S := S) (G := G.X) (OnBase X).toBase)).vcomp
        (gSqSnd (S := S) (G := G.X)) := by
    rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).faceDrop_fst,
      ← strongTrans_vcomp_assoc]
  have h2 : ((ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
        (trivialDmStackGroupAction G X).schemeProdCompare).vcomp
        (gSqSnd (S := S) (G := G.X)) =
      ofPresheafHom (yoneda.map g₂) := by
    rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).schemeProdCompare_snd]
    change (ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
      (ofPresheafHom (yoneda.map (snd G.X G.X).left)) = _
    rw [ofPresheafHom_yoneda_comp, pairOverLeft_snd]
  have h3 : ((tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (trivialDmStackGroupAction G X).faceDrop).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      (tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase) := by
    rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).faceDrop_snd]
  exact twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
    (eqToIso h1 ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_fstIso G W g₁ g₂ x hg hx)
        (gSqSnd (S := S) (G := G.X)) ≪≫
      eqToIso h2 ≪≫
      (actionProductLiftOfSchemes_fstIso G W g₂ x (hg.symm.trans hx)).symm)
    (eqToIso h3 ≪≫
      tripDomLiftOfSchemes_sndIso G W g₁ g₂ x hg hx ≪≫
      (actionProductLiftOfSchemes_sndIso G W g₂ x (hg.symm.trans hx)).symm)

/-- Composing `tripDomLiftOfSchemes` with `coherentActionWhiskerMap` yields
`actionProductLiftOfSchemes` on `(g₁, a)` whenever `a` lifts `act(g₂, x)`. -/
def tripDomLiftOfSchemes_coherentActionWhisker {S : Scheme.{u}} (G : Grp (Over S))
    {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hOver : act.vcomp (OnBase X).toBase = (groupSchemeActionProduct G.X (OnBase X)).toBase)
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (x a : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase)
    (β : Cell(schemeStack T, (OnBase X).X;
      (ofPresheafHom (yoneda.map a)).vcomp W.toX,
      (actionProductLiftOfSchemes G W g₂ x (hg.symm.trans hx)).vcomp act)) :
    Cell(schemeStack T, (groupSchemeActionProduct G.X (OnBase X)).X;
      (tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp (coherentActionWhiskerMap G act hOver),
      actionProductLiftOfSchemes G W g₁ a (by
        have ha : a ≫ schemeChartToBase W (OnBase X).toBase =
            x ≫ schemeChartToBase W (OnBase X).toBase :=
          schemeChart_comp_toBase_eq_of_cell W (OnBase X).toBase a
            (x ≫ schemeChartToBase W (OnBase X).toBase)
            ((actionProductLiftOfSchemes G W g₂ x (hg.symm.trans hx)).vcomp act) β (by
              rw [strongTrans_vcomp_assoc, hOver, actionProductLiftOfSchemes_toBase])
        rw [ha, hx])) := by
  have haOver : g₁ ≫ G.X.hom = a ≫ schemeChartToBase W (OnBase X).toBase := by
    have ha : a ≫ schemeChartToBase W (OnBase X).toBase =
        x ≫ schemeChartToBase W (OnBase X).toBase :=
      schemeChart_comp_toBase_eq_of_cell W (OnBase X).toBase a
        (x ≫ schemeChartToBase W (OnBase X).toBase)
        ((actionProductLiftOfSchemes G W g₂ x (hg.symm.trans hx)).vcomp act) β (by
          rw [strongTrans_vcomp_assoc, hOver, actionProductLiftOfSchemes_toBase])
    rw [ha, hx]
  have h1 : ((ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
        (trivialDmStackGroupAction G X).schemeProdCompare).vcomp
        (gSqFst (S := S) (G := G.X)) =
      ofPresheafHom (yoneda.map g₁) := by
    rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).schemeProdCompare_fst]
    change (ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
      (ofPresheafHom (yoneda.map (fst G.X G.X).left)) = _
    rw [ofPresheafHom_yoneda_comp, pairOverLeft_fst]
  exact twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
    (eqToIso (strongTrans_vcomp_assoc _ _ _) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes G W g₁ g₂ x hg hx)
        (coherentActionWhiskerMap_fstIso G act hOver) ≪≫
      eqToIso (strongTrans_vcomp_assoc _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_fstIso G W g₁ g₂ x hg hx)
        (gSqFst (S := S) (G := G.X)) ≪≫
      eqToIso h1 ≪≫
      (actionProductLiftOfSchemes_fstIso G W g₁ a haOver).symm)
    (eqToIso (strongTrans_vcomp_assoc _ _ _) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes G W g₁ g₂ x hg hx)
        (coherentActionWhiskerMap_sndIso G act hOver) ≪≫
      eqToIso (strongTrans_vcomp_assoc _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_faceDrop G W g₁ g₂ x hg hx) act ≪≫
      β.symm ≪≫
      (actionProductLiftOfSchemes_sndIso G W g₁ a haOver).symm)

/-- Compatibility of `tripDomLiftOfSchemes` with `tripActionProductMap G i` across a chart `c`. -/
def tripDomLiftOfSchemes_map {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    {hF : IsDeligneMumford (OnBase F).X} {hX : IsDeligneMumford (OnBase X).X}
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX))
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (xF : T ⟶ c.source.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = xF ≫ schemeChartToBase c.source (OnBase F).toBase) :
    Cell(schemeStack T, tripDom (S := S) (G := G.X) (OnBase X).toBase;
      (tripDomLiftOfSchemes G c.source g₁ g₂ xF hg hx).vcomp (tripActionProductMap G i),
      tripDomLiftOfSchemes G c.target g₁ g₂ (xF ≫ c.schemeMap) hg (by
        rw [hx, Category.assoc,
          chartSchemeMap_comp_toBase (toBaseF := (OnBase F).toBase) (toBaseX := (OnBase X).toBase)
            i.w c])) := by
  have hTgt : g₁ ≫ G.X.hom =
      (xF ≫ c.schemeMap) ≫ schemeChartToBase c.target (OnBase X).toBase := by
    rw [hx, Category.assoc,
      chartSchemeMap_comp_toBase (toBaseF := (OnBase F).toBase) (toBaseX := (OnBase X).toBase)
        i.w c]
  have h1 : (ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
        (trivialDmStackGroupAction G F).schemeProdCompare =
      (ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
        (trivialDmStackGroupAction G X).schemeProdCompare := rfl
  have h2 : (ofPresheafHom (yoneda.map xF)).vcomp
        ((ofPresheafHom (yoneda.map c.schemeMap)).vcomp c.target.toX) =
      (ofPresheafHom (yoneda.map (xF ≫ c.schemeMap))).vcomp c.target.toX := by
    rw [← strongTrans_vcomp_assoc, ofPresheafHom_yoneda_comp]
  exact twoFibreProductHomIso (gSqToS (S := S) (G := G.X)) (OnBase X).toBase
    (eqToIso (strongTrans_vcomp_assoc _ _ _) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes G c.source g₁ g₂ xF hg hx)
        (tripActionProductMap_fstIso G i) ≪≫
      tripDomLiftOfSchemes_fstIso G c.source g₁ g₂ xF hg hx ≪≫
      eqToIso h1 ≪≫
      (tripDomLiftOfSchemes_fstIso G c.target g₁ g₂ (xF ≫ c.schemeMap) hg hTgt).symm)
    (eqToIso (strongTrans_vcomp_assoc _ _ _) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes G c.source g₁ g₂ xF hg hx)
        (tripActionProductMap_sndIso G i) ≪≫
      eqToIso (strongTrans_vcomp_assoc _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_sndIso G c.source g₁ g₂ xF hg hx)
        i.left ≪≫
      eqToIso (strongTrans_vcomp_assoc _ _ _) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (ofPresheafHom (yoneda.map xF)) (chartSquareCell c).symm ≪≫
      eqToIso h2 ≪≫
      (tripDomLiftOfSchemes_sndIso G c.target g₁ g₂ (xF ≫ c.schemeMap) hg hTgt).symm)

/-- Two 2-cells into `(groupSchemeActionProduct G.X (OnBase X)).X` are equal iff their
second projections into `(OnBase X).X` are equal (the first projections into `schemeStack G.X.left`
are automatically equal). -/
theorem actionProduct_cell_ext {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    {K : StackInGroupoids.{u}}
    {φ₁ φ₂ : StackInGroupoids.Hom K (groupSchemeActionProduct G.X (OnBase X)).X}
    (α β : Cell(K, (groupSchemeActionProduct G.X (OnBase X)).X; φ₁, φ₂))
    (h : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))) :
    α = β := by
  apply strongTrans_iso_ext
  intro V k
  apply Limits.CategoricalPullback.hom_ext
  · exact schemeStack_hom_subsingleton V _ _
  · exact NatTrans.congr_app (congrArg (fun φ => (φ.hom.as.app V).toNatTrans) h) k

/-- First projection of `pairOverLeft`. -/
theorem pairOverLeft_comp_fst {S : Scheme.{u}} (G : Grp (Over S)) {T : Scheme.{u}}
    (g₁ g₂ : T ⟶ G.X.left) (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom) :
    pairOverLeft G g₁ g₂ hg ≫ (fst G.X G.X).left = g₁ :=
  pairOverLeft_fst G g₁ g₂ hg

/-- Second projection of `pairOverLeft`. -/
theorem pairOverLeft_comp_snd {S : Scheme.{u}} (G : Grp (Over S)) {T : Scheme.{u}}
    (g₁ g₂ : T ⟶ G.X.left) (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom) :
    pairOverLeft G g₁ g₂ hg ≫ (snd G.X G.X).left = g₂ :=
  pairOverLeft_snd G g₁ g₂ hg

/-- Multiplication of `pairOverLeft`. -/
theorem pairOverLeft_comp_mul {S : Scheme.{u}} (G : Grp (Over S)) {T : Scheme.{u}}
    (g₁ g₂ : T ⟶ G.X.left) (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom) :
    pairOverLeft G g₁ g₂ hg ≫ (μ[G.X]).left = pullback.lift g₁ g₂ hg ≫ (μ[G.X]).left :=
  pairOverLeft_mul G g₁ g₂ hg

/-- Precomposition of `pairOverLeft` with a scheme morphism `k : T₀ ⟶ T`. -/
theorem comp_pairOverLeft {S : Scheme.{u}} (G : Grp (Over S)) {T₀ T : Scheme.{u}}
    (k : T₀ ⟶ T) (g₁ g₂ : T ⟶ G.X.left) (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom) :
    k ≫ pairOverLeft G g₁ g₂ hg =
      pairOverLeft G (k ≫ g₁) (k ≫ g₂) (by rw [Category.assoc, hg, Category.assoc]) := by
  have hg' : (k ≫ g₁) ≫ G.X.hom = (k ≫ g₂) ≫ G.X.hom := by
    rw [Category.assoc, hg, Category.assoc]
  have hOver : (Over.homMk k rfl : Over.mk (k ≫ g₁ ≫ G.X.hom) ⟶ Over.mk (g₁ ≫ G.X.hom)) ≫
      CartesianMonoidalCategory.lift (T := Over.mk (g₁ ≫ G.X.hom))
        (Over.homMk g₁ rfl : Over.mk (g₁ ≫ G.X.hom) ⟶ G.X)
        (Over.homMk g₂ hg.symm : Over.mk (g₁ ≫ G.X.hom) ⟶ G.X) =
      CartesianMonoidalCategory.lift (T := Over.mk ((k ≫ g₁) ≫ G.X.hom))
        (Over.homMk (k ≫ g₁) rfl : Over.mk ((k ≫ g₁) ≫ G.X.hom) ⟶ G.X)
        (Over.homMk (k ≫ g₂) hg'.symm : Over.mk ((k ≫ g₁) ≫ G.X.hom) ⟶ G.X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]; ext; rfl
    · rw [Category.assoc, lift_snd, lift_snd]; ext; rfl
  exact congrArg CommaMorphism.left hOver

/-- Second-projection formula for `actionProductLiftOfSchemes_precomp`. -/
theorem actionProductLiftOfSchemes_precomp_snd {S : Scheme.{u}} (G : Grp (Over S))
    {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T' T : Scheme.{u}} (k : T' ⟶ T) (g : T ⟶ G.X.left) (x : T ⟶ W.U)
    (h : g ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    let hk : (k ≫ g) ≫ G.X.hom = (k ≫ x) ≫ schemeChartToBase W (OnBase X).toBase := by
      rw [Category.assoc, h, Category.assoc]
    let kHom : StackInGroupoids.Hom (schemeStack T') (schemeStack T) :=
      ofPresheafHom (yoneda.map k)
    have h2 : (kHom.vcomp (actionProductLiftOfSchemes G W g x h)).vcomp
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
        kHom.vcomp ((actionProductLiftOfSchemes G W g x h).vcomp
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))) :=
      strongTrans_vcomp_assoc _ _ _
    have h3 : kHom.vcomp ((ofPresheafHom (yoneda.map x)).vcomp W.toX) =
        (ofPresheafHom (yoneda.map (k ≫ x))).vcomp W.toX := by
      rw [← strongTrans_vcomp_assoc, ofPresheafHom_yoneda_comp]
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (actionProductLiftOfSchemes_precomp G W k g x h)
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T') ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ h2 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) kHom
        (actionProductLiftOfSchemes_sndIso G W g x h) ≪≫
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T') ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ h3 ≪≫
      (actionProductLiftOfSchemes_sndIso G W (k ≫ g) (k ≫ x) hk).symm := by
  intro hk kHom h2 h3
  unfold actionProductLiftOfSchemes_precomp
  exact twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X))
    (OnBase X).toBase _ _

/-- Second-projection formula for `actionProductLiftOfSchemes_unit`. -/
theorem actionProductLiftOfSchemes_unit_snd {S : Scheme.{u}} (G : Grp (Over S))
    {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g : T ⟶ G.X.left) (x : T ⟶ W.U)
    (h : g ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase)
    (hg : g = x ≫ schemeChartToBase W (OnBase X).toBase ≫ (η[G.X]).left) :
    have hSnd : (((ofPresheafHom (yoneda.map x)).vcomp W.toX).vcomp
          (trivialDmStackGroupAction G X).unitMap).vcomp
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
        ((ofPresheafHom (yoneda.map x)).vcomp W.toX).vcomp
          (Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor) := by
      rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).unitMap_snd]
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (actionProductLiftOfSchemes_unit G W g x h hg)
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      actionProductLiftOfSchemes_sndIso G W g x h ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor _).symm ≪≫
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ hSnd.symm := by
  intro hSnd
  unfold actionProductLiftOfSchemes_unit
  exact twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X))
    (OnBase X).toBase _ _

/-- Second-projection formula for `actionProductLiftOfSchemes_map`. -/
theorem actionProductLiftOfSchemes_map_snd {S : Scheme.{u}} (G : Grp (Over S))
    {F X : FppfSliceStack S}
    {hF : IsDeligneMumford (OnBase F).X} {hX : IsDeligneMumford (OnBase X).X}
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX))
    {T : Scheme.{u}} (g : T ⟶ G.X.left) (xF : T ⟶ c.source.U)
    (h : g ≫ G.X.hom = xF ≫ schemeChartToBase c.source (OnBase F).toBase) :
    let hTgt : g ≫ G.X.hom = (xF ≫ c.schemeMap) ≫ schemeChartToBase c.target (OnBase X).toBase := by
      rw [h, Category.assoc,
        chartSchemeMap_comp_toBase (toBaseF := (OnBase F).toBase) (toBaseX := (OnBase X).toBase)
          i.w c]
    have h2 : ((actionProductLiftOfSchemes G c.source g xF h).vcomp
          (groupSchemeActionProductMap G.X i).left).vcomp
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
        ((actionProductLiftOfSchemes G c.source g xF h).vcomp
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).vcomp i.left := by
      rw [strongTrans_vcomp_assoc]
      exact (congrArg (Pseudofunctor.StrongTrans.vcomp (actionProductLiftOfSchemes G c.source g xF h))
        (groupSchemeActionProductMap_projections G.X i).2).trans (strongTrans_vcomp_assoc _ _ _).symm
    have h3 : ((ofPresheafHom (yoneda.map xF)).vcomp c.source.toX).vcomp i.left =
        (ofPresheafHom (yoneda.map xF)).vcomp (c.source.toX.vcomp i.left) :=
      strongTrans_vcomp_assoc _ _ _
    have h4 : (ofPresheafHom (yoneda.map xF)).vcomp
          ((ofPresheafHom (yoneda.map c.schemeMap)).vcomp c.target.toX) =
        (ofPresheafHom (yoneda.map (xF ≫ c.schemeMap))).vcomp c.target.toX := by
      rw [← strongTrans_vcomp_assoc, ofPresheafHom_yoneda_comp]
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (actionProductLiftOfSchemes_map G i c g xF h)
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ h2 ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (actionProductLiftOfSchemes_sndIso G c.source g xF h) i.left ≪≫
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ h3 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (ofPresheafHom (yoneda.map xF)) (chartSquareCell c).symm ≪≫
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ h4 ≪≫
      (actionProductLiftOfSchemes_sndIso G c.target g (xF ≫ c.schemeMap) hTgt).symm := by
  intro hTgt h2 h3 h4
  unfold actionProductLiftOfSchemes_map
  exact twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X))
    (OnBase X).toBase _ _

/-- Precomposition of `tripDomLiftOfSchemes` with a scheme morphism `k : T₀ ⟶ T`. -/
def tripDomLiftOfSchemes_precomp {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T₀ T : Scheme.{u}} (k : T₀ ⟶ T) (g₁ g₂ : T ⟶ G.X.left) (x : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    Cell(schemeStack T₀, tripDom (S := S) (G := G.X) (OnBase X).toBase;
      (ofPresheafHom (yoneda.map k)).vcomp (tripDomLiftOfSchemes G W g₁ g₂ x hg hx),
      tripDomLiftOfSchemes G W (k ≫ g₁) (k ≫ g₂) (k ≫ x)
        (by rw [Category.assoc, hg, Category.assoc])
        (by rw [Category.assoc, hx, Category.assoc])) := by
  have hg' : (k ≫ g₁) ≫ G.X.hom = (k ≫ g₂) ≫ G.X.hom := by
    rw [Category.assoc, hg, Category.assoc]
  have hx' : (k ≫ g₁) ≫ G.X.hom = (k ≫ x) ≫ schemeChartToBase W (OnBase X).toBase := by
    rw [Category.assoc, hx, Category.assoc]
  let kHom : StackInGroupoids.Hom (schemeStack T₀) (schemeStack T) :=
    ofPresheafHom (yoneda.map k)
  let q := tripDomLiftOfSchemes G W g₁ g₂ x hg hx
  let q' := tripDomLiftOfSchemes G W (k ≫ g₁) (k ≫ g₂) (k ≫ x) hg' hx'
  have hFst1 : (kHom.vcomp q).vcomp (tripFst (S := S) (G := G.X) (OnBase X).toBase) =
      kHom.vcomp (q.vcomp (tripFst (S := S) (G := G.X) (OnBase X).toBase)) :=
    strongTrans_vcomp_assoc _ _ _
  have hFst2 : kHom.vcomp ((ofPresheafHom (yoneda.map (pairOverLeft G g₁ g₂ hg))).vcomp
        (trivialDmStackGroupAction G X).schemeProdCompare) =
      (ofPresheafHom (yoneda.map (pairOverLeft G (k ≫ g₁) (k ≫ g₂) hg'))).vcomp
        (trivialDmStackGroupAction G X).schemeProdCompare := by
    rw [← strongTrans_vcomp_assoc, ofPresheafHom_yoneda_comp, comp_pairOverLeft]
  have hSnd1 : (kHom.vcomp q).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
          (OnBase X).toBase) =
      kHom.vcomp (q.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
          (OnBase X).toBase)) :=
    strongTrans_vcomp_assoc _ _ _
  have hSnd2 : kHom.vcomp ((ofPresheafHom (yoneda.map x)).vcomp W.toX) =
      (ofPresheafHom (yoneda.map (k ≫ x))).vcomp W.toX := by
    rw [← strongTrans_vcomp_assoc, ofPresheafHom_yoneda_comp]
  let α₁ : Cell(schemeStack T₀, gSq (S := S) (G := G.X);
      (kHom.vcomp q).vcomp (tripFst (S := S) (G := G.X) (OnBase X).toBase),
      q'.vcomp (tripFst (S := S) (G := G.X) (OnBase X).toBase)) :=
    eqToIso hFst1 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) kHom
        (tripDomLiftOfSchemes_fstIso G W g₁ g₂ x hg hx) ≪≫
      eqToIso hFst2 ≪≫
      (tripDomLiftOfSchemes_fstIso G W (k ≫ g₁) (k ≫ g₂) (k ≫ x) hg' hx').symm
  let α₂ : Cell(schemeStack T₀, (OnBase X).X;
      (kHom.vcomp q).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
          (OnBase X).toBase),
      q'.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
          (OnBase X).toBase)) :=
    eqToIso hSnd1 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) kHom
        (tripDomLiftOfSchemes_sndIso G W g₁ g₂ x hg hx) ≪≫
      eqToIso hSnd2 ≪≫
      (tripDomLiftOfSchemes_sndIso G W (k ≫ g₁) (k ≫ g₂) (k ≫ x) hg' hx').symm
  exact twoFibreProductHomIso (gSqToS (S := S) (G := G.X)) (OnBase X).toBase α₁ α₂

/-- Second-projection formula for `tripDomLiftOfSchemes_precomp`. -/
theorem tripDomLiftOfSchemes_precomp_snd {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T₀ T : Scheme.{u}} (k : T₀ ⟶ T) (g₁ g₂ : T ⟶ G.X.left) (x : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    let hg' : (k ≫ g₁) ≫ G.X.hom = (k ≫ g₂) ≫ G.X.hom := by
      rw [Category.assoc, hg, Category.assoc]
    let hx' : (k ≫ g₁) ≫ G.X.hom = (k ≫ x) ≫ schemeChartToBase W (OnBase X).toBase := by
      rw [Category.assoc, hx, Category.assoc]
    let kHom : StackInGroupoids.Hom (schemeStack T₀) (schemeStack T) :=
      ofPresheafHom (yoneda.map k)
    have hSnd1 : (kHom.vcomp (tripDomLiftOfSchemes G W g₁ g₂ x hg hx)).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
            (OnBase X).toBase) =
        kHom.vcomp ((tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
            (OnBase X).toBase)) :=
      strongTrans_vcomp_assoc _ _ _
    have hSnd2 : kHom.vcomp ((ofPresheafHom (yoneda.map x)).vcomp W.toX) =
        (ofPresheafHom (yoneda.map (k ≫ x))).vcomp W.toX := by
      rw [← strongTrans_vcomp_assoc, ofPresheafHom_yoneda_comp]
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_precomp G W k g₁ g₂ x hg hx)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
          (OnBase X).toBase) =
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T₀) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ hSnd1 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) kHom
        (tripDomLiftOfSchemes_sndIso G W g₁ g₂ x hg hx) ≪≫
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T₀) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ hSnd2 ≪≫
      (tripDomLiftOfSchemes_sndIso G W (k ≫ g₁) (k ≫ g₂) (k ≫ x) hg' hx').symm := by
  intro hg' hx' kHom hSnd1 hSnd2
  unfold tripDomLiftOfSchemes_precomp
  exact twoFibreProductHomIso_whiskerRight_snd (gSqToS (S := S) (G := G.X))
    (OnBase X).toBase _ _

/-- Second-projection formula for `tripDomLiftOfSchemes_mulWhisker`. -/
theorem tripDomLiftOfSchemes_mulWhisker_snd {S : Scheme.{u}} (G : Grp (Over S))
    {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (x : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    let hMulOver : (pullback.lift g₁ g₂ hg ≫ (μ[G.X]).left) ≫ G.X.hom =
        x ≫ schemeChartToBase W (OnBase X).toBase := by
      rw [← pairOverLeft_comp_mul G g₁ g₂ hg, Category.assoc, Over.w (μ[G.X])]
      change pairOverLeft G g₁ g₂ hg ≫ (fst G.X G.X).left ≫ G.X.hom = _
      rw [← Category.assoc, pairOverLeft_comp_fst, hx]
    have h3 : ((tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
          (trivialDmStackGroupAction G X).mulWhisker).vcomp
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
        (tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase) := by
      rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).mulWhisker_snd]
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_mulWhisker G W g₁ g₂ x hg hx)
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ h3 ≪≫
      tripDomLiftOfSchemes_sndIso G W g₁ g₂ x hg hx ≪≫
      (actionProductLiftOfSchemes_sndIso G W _ x hMulOver).symm := by
  intro hMulOver h3
  unfold tripDomLiftOfSchemes_mulWhisker
  exact twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X))
    (OnBase X).toBase _ _

/-- Second-projection formula for `tripDomLiftOfSchemes_faceDrop`. -/
theorem tripDomLiftOfSchemes_faceDrop_snd {S : Scheme.{u}} (G : Grp (Over S))
    {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (x : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase) :
    have h3 : ((tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
          (trivialDmStackGroupAction G X).faceDrop).vcomp
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
        (tripDomLiftOfSchemes G W g₁ g₂ x hg hx).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase) := by
      rw [strongTrans_vcomp_assoc, (trivialDmStackGroupAction G X).faceDrop_snd]
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_faceDrop G W g₁ g₂ x hg hx)
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ h3 ≪≫
      tripDomLiftOfSchemes_sndIso G W g₁ g₂ x hg hx ≪≫
      (actionProductLiftOfSchemes_sndIso G W g₂ x (hg.symm.trans hx)).symm := by
  intro h3
  unfold tripDomLiftOfSchemes_faceDrop
  exact twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X))
    (OnBase X).toBase _ _

/-- Second-projection formula for `tripDomLiftOfSchemes_coherentActionWhisker`. -/
theorem tripDomLiftOfSchemes_coherentActionWhisker_snd {S : Scheme.{u}} (G : Grp (Over S))
    {X : FppfSliceStack S}
    (W : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor)
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hOver : act.vcomp (OnBase X).toBase = (groupSchemeActionProduct G.X (OnBase X)).toBase)
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (x a : T ⟶ W.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = x ≫ schemeChartToBase W (OnBase X).toBase)
    (β : Cell(schemeStack T, (OnBase X).X;
      (ofPresheafHom (yoneda.map a)).vcomp W.toX,
      (actionProductLiftOfSchemes G W g₂ x (hg.symm.trans hx)).vcomp act)) :
    let haOver : g₁ ≫ G.X.hom = a ≫ schemeChartToBase W (OnBase X).toBase := by
      have ha : a ≫ schemeChartToBase W (OnBase X).toBase =
          x ≫ schemeChartToBase W (OnBase X).toBase :=
        schemeChart_comp_toBase_eq_of_cell W (OnBase X).toBase a
          (x ≫ schemeChartToBase W (OnBase X).toBase)
          ((actionProductLiftOfSchemes G W g₂ x (hg.symm.trans hx)).vcomp act) β (by
            rw [strongTrans_vcomp_assoc, hOver, actionProductLiftOfSchemes_toBase])
      rw [ha, hx]
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_coherentActionWhisker G W act hOver g₁ g₂ x a hg hx β)
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) =
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc _ _ _) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes G W g₁ g₂ x hg hx)
        (coherentActionWhiskerMap_sndIso G act hOver) ≪≫
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_faceDrop G W g₁ g₂ x hg hx) act ≪≫
      β.symm ≪≫
      (actionProductLiftOfSchemes_sndIso G W g₁ a haOver).symm := by
  intro haOver
  unfold tripDomLiftOfSchemes_coherentActionWhisker
  exact twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X))
    (OnBase X).toBase _ _

/-- Second-projection formula for `tripDomLiftOfSchemes_map`. -/
theorem tripDomLiftOfSchemes_map_snd {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    {hF : IsDeligneMumford (OnBase F).X} {hX : IsDeligneMumford (OnBase X).X}
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX))
    {T : Scheme.{u}} (g₁ g₂ : T ⟶ G.X.left) (xF : T ⟶ c.source.U)
    (hg : g₁ ≫ G.X.hom = g₂ ≫ G.X.hom)
    (hx : g₁ ≫ G.X.hom = xF ≫ schemeChartToBase c.source (OnBase F).toBase) :
    let hTgt : g₁ ≫ G.X.hom =
        (xF ≫ c.schemeMap) ≫ schemeChartToBase c.target (OnBase X).toBase := by
      rw [hx, Category.assoc,
        chartSchemeMap_comp_toBase (toBaseF := (OnBase F).toBase) (toBaseX := (OnBase X).toBase)
          i.w c]
    have h2 : (ofPresheafHom (yoneda.map xF)).vcomp
          ((ofPresheafHom (yoneda.map c.schemeMap)).vcomp c.target.toX) =
        (ofPresheafHom (yoneda.map (xF ≫ c.schemeMap))).vcomp c.target.toX := by
      rw [← strongTrans_vcomp_assoc, ofPresheafHom_yoneda_comp]
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_map G i c g₁ g₂ xF hg hx)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
          (OnBase X).toBase) =
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc _ _ _) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes G c.source g₁ g₂ xF hg hx)
        (tripActionProductMap_sndIso G i) ≪≫
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (tripDomLiftOfSchemes_sndIso G c.source g₁ g₂ xF hg hx) i.left ≪≫
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc _ _ _) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (ofPresheafHom (yoneda.map xF)) (chartSquareCell c).symm ≪≫
      @eqToIso (StackInGroupoids.toSchPseudofunctor (schemeStack T) ⟶
          StackInGroupoids.toSchPseudofunctor (OnBase X).X)
        Pseudofunctor.StrongTrans.homCategory _ _ h2 ≪≫
      (tripDomLiftOfSchemes_sndIso G c.target g₁ g₂ (xF ≫ c.schemeMap) hg hTgt).symm := by
  intro hTgt h2
  unfold tripDomLiftOfSchemes_map
  exact twoFibreProductHomIso_whiskerRight_snd (gSqToS (S := S) (G := G.X))
    (OnBase X).toBase _ _

end HodgeAtoms
