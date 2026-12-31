module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalChartRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineOnCompositeChart
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineOnCompositeChart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalLineNormalizedEquation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalShiftedOverlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalPastedRefinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalChartLineEqOfSameFamily
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Any two outer Cartesian squares for the same target chart with the same pasted 2-cell induce
the same composite-chart line identification. -/
theorem nodalSquareLine_other_outer {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {a : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {p : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (V : NodalSchemeChart p)
    (outer₁ outer₂ : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a])
    (h₁ : cartesianSquareCell outer₁ = (@asIso _ _ _ _ (Bicategory.rightAdjointSquare.hcomp
        (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)))
    (h₂ : cartesianSquareCell outer₂ = (@asIso _ _ _ _ (Bicategory.rightAdjointSquare.hcomp
        (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom))) :
    D.lineOnCompositeChart V outer₂ = D.lineOnCompositeChart V outer₁ := by
  let U₁ : NodalSchemeChart f :=
    ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a, V.toCurve.vcomp k,
      V.family, V.prestable, outer₁⟩
  let idC : Cell(schemeStack V.curve, X; V.toCurve.vcomp k, V.toCurve.vcomp k) :=
    @Iso.refl _ Pseudofunctor.StrongTrans.homCategory (V.toCurve.vcomp k)
  let idB : Cell(schemeStack V.base, S; V.toBase.vcomp a, V.toBase.vcomp a) :=
    @Iso.refl _ Pseudofunctor.StrongTrans.homCategory (V.toBase.vcomp a)
  have hcell :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) idC f ≪≫
        cartesianSquareCell outer₂ =
      cartesianSquareCell U₁.cartesian ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap V.family) idB := by
    apply Iso.ext
    simp only [idC, idB, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Iso.refl_hom]
    rw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact congrArg Iso.hom (h₂.trans h₁.symm)
  have heq := nodalChartLineEqOfSameFamily D U₁ (V.toBase.vcomp a) (V.toCurve.vcomp k) outer₂
    idB idC hcell
  rw [etaleModuleTwoIso_refl] at heq
  simp only [Iso.refl_hom, NatTrans.id_app, Category.id_comp] at heq
  rw [NodalTraceDescent.lineOnCompositeChart_def, NodalTraceDescent.lineOnCompositeChart_def]
  exact heq

private theorem isIso_of_comp_eq_comp_iso.{uC, vC} {C : Type uC} [Category.{vC} C]
    {A B D E : C} (i : A ⟶ B) (a : B ≅ D) (a' : A ≅ E) (d : E ⟶ D)
    (hd : IsIso d) (h : a'.hom ≫ d = i ≫ a.hom) : IsIso i := by
  haveI : IsIso d := hd
  haveI : IsIso (i ≫ a.hom) := by rw [← h]; infer_instance
  exact IsIso.of_isIso_comp_right i a.hom

private theorem nodalChartSingleComp_isIso
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (U : NodalSchemeChart f) :
    IsIso (ringedToposSinglePullbackComparison E[U.toCurve, hX, DM[U.curve]] (-1) D.data.line) := by
  have hu := nodalLineNormalizedEquation D U
  letI := U.prestable
  exact isIso_of_comp_eq_comp_iso _
    ((Shift[schemeStack U.curve]).mapIso (D.data.chart U).line)
    (D.data.chart U).shifted
    (nativeEtaleSingleComparison U.curve (-1)
      (schemeNodalDualizingLine (𝟙 U.base) U.family U.family (Category.comp_id U.family)))
    hu.1 hu.2

private def compositeChartLineHom
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {p : StackInGroupoids.Hom Y T}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {hY : IsDeligneMumford Y} {hT : IsDeligneMumford T}
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (Z : NodalSchemeChart p)
    (aZ : StackInGroupoids.Hom (schemeStack Z.base) S)
    (xZ : StackInGroupoids.Hom (schemeStack Z.curve) X)
    (outerZ : Square[(schemeStack Z.curve).toSchPseudofunctor;
      xZ, schemeStackMap Z.family; f, aZ]) :
    (P(E[xZ, hX, DM[Z.curve]])).obj D.data.line ⟶
      (P(E[Z.toCurve, hY, DM[Z.curve]])).obj D'.data.line :=
  (D.data.chart
    ⟨Z.base, Z.baseCompact, Z.baseQuasiSeparated, Z.curve, aZ, xZ,
      Z.family, Z.prestable, outerZ⟩).line.hom ≫ (D'.data.chart Z).line.inv

private def compositeChartShiftedHom
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {p : StackInGroupoids.Hom Y T}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {hY : IsDeligneMumford Y} {hT : IsDeligneMumford T}
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (Z : NodalSchemeChart p)
    (aZ : StackInGroupoids.Hom (schemeStack Z.base) S)
    (xZ : StackInGroupoids.Hom (schemeStack Z.curve) X)
    (outerZ : Square[(schemeStack Z.curve).toSchPseudofunctor;
      xZ, schemeStackMap Z.family; f, aZ]) :
    (L(E[xZ, hX, DM[Z.curve]])).obj ((Shift[X]).obj D.data.line) ⟶
      (L(E[Z.toCurve, hY, DM[Z.curve]])).obj ((Shift[Y]).obj D'.data.line) :=
  (D.data.chart
    ⟨Z.base, Z.baseCompact, Z.baseQuasiSeparated, Z.curve, aZ, xZ,
      Z.family, Z.prestable, outerZ⟩).shifted.hom ≫ (D'.data.chart Z).shifted.inv

private theorem nodalSquareChartRatio_single
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {p : StackInGroupoids.Hom Y T}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (Z : NodalSchemeChart p)
    (aZ : StackInGroupoids.Hom (schemeStack Z.base) S)
    (xZ : StackInGroupoids.Hom (schemeStack Z.curve) X)
    (outerZ : Square[(schemeStack Z.curve).toSchPseudofunctor;
      xZ, schemeStackMap Z.family; f, aZ]) :
    let iZ := ringedToposSinglePullbackComparison E[xZ, hX, DM[Z.curve]] (-1) D.data.line
    let jZ := ringedToposSinglePullbackComparison E[Z.toCurve, hY, DM[Z.curve]] (-1) D'.data.line
    IsIso iZ ∧ IsIso jZ ∧
      iZ ≫ (Shift[schemeStack Z.curve]).map (compositeChartLineHom D D' Z aZ xZ outerZ) =
      compositeChartShiftedHom D D' Z aZ xZ outerZ ≫ jZ := by
  intro iZ jZ
  let UZ : NodalSchemeChart f :=
    ⟨Z.base, Z.baseCompact, Z.baseQuasiSeparated, Z.curve, aZ, xZ,
      Z.family, Z.prestable, outerZ⟩
  have h1 := nodalChartSingleComp_isIso hX hS D UZ
  have h2 := nodalChartSingleComp_isIso hY hT D' Z
  have hu := nodalLineNormalizedEquation D UZ
  have hz := nodalLineNormalizedEquation D' Z
  dsimp only [UZ] at h1 hu
  refine ⟨h1, h2, ?_⟩
  dsimp only [compositeChartLineHom, compositeChartShiftedHom]
  haveI : IsIso ((Shift[schemeStack Z.curve]).map (D'.data.chart Z).line.hom) :=
    ((Shift[schemeStack Z.curve]).mapIso (D'.data.chart Z).line).isIso_hom
  apply (cancel_mono ((Shift[schemeStack Z.curve]).map (D'.data.chart Z).line.hom)).mp
  rw [Category.assoc, ← (Shift[schemeStack Z.curve]).map_comp, Category.assoc,
    (D'.data.chart Z).line.inv_hom_id, Category.comp_id, ← hu.2,
    Category.assoc, Category.assoc, ← hz.2, (D'.data.chart Z).shifted.inv_hom_id_assoc]

private theorem nodalShiftedOverlap_wrapped
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {p : StackInGroupoids.Hom Y T}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {hY : IsDeligneMumford Y} {hT : IsDeligneMumford T}
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    {W V : NodalSchemeChart p} (r : NodalChartRefinement W V)
    (aW : StackInGroupoids.Hom (schemeStack W.base) S)
    (xW : StackInGroupoids.Hom (schemeStack W.curve) X)
    (aV : StackInGroupoids.Hom (schemeStack V.base) S)
    (xV : StackInGroupoids.Hom (schemeStack V.curve) X)
    (outerW : Square[(schemeStack W.curve).toSchPseudofunctor;
      xW, schemeStackMap W.family; f, aW])
    (outerV : Square[(schemeStack V.curve).toSchPseudofunctor;
      xV, schemeStackMap V.family; f, aV])
    (s : NodalChartRefinement (f := f)
      ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve, aW, xW, W.family, W.prestable, outerW⟩
      ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, aV, xV, V.family, V.prestable, outerV⟩)
    (hsBase : s.baseMap = r.baseMap) (hsCurve : s.curveMap = r.curveMap)
    (cc : Cell(schemeStack V.curve, X; (schemeStackMap r.curveMap).vcomp xW, xV))
    (hsCC : HEq s.curveCell cc) :
    (dmEtaleDerivedTriangleComparison xW (schemeStackMap r.curveMap) xV cc
        (DM[W.curve]) hX (DM[V.curve])).inv.app ((Shift[X]).obj D.data.line) ≫
      (L(E[schemeStackMap r.curveMap, DM[W.curve], DM[V.curve]])).map
        (compositeChartShiftedHom D D' W aW xW outerW) ≫
      (dmEtaleDerivedTriangleComparison W.toCurve (schemeStackMap r.curveMap) V.toCurve
        r.curveCell (DM[W.curve]) hY (DM[V.curve])).hom.app ((Shift[Y]).obj D'.data.line) =
    compositeChartShiftedHom D D' V aV xV outerV :=
  nodalShiftedOverlap D D' r aW xW aV xV outerW outerV s hsBase hsCurve cc hsCC

private theorem chart_overlap_chase.{uM, vM, uD, vD}
    {M₁ : Type uM} [Category.{vM} M₁] {M₂ : Type uM} [Category.{vM} M₂]
    {D₁ : Type uD} [Category.{vD} D₁] {D₂ : Type uD} [Category.{vD} D₂]
    (Sh₁ : M₁ ⥤ D₁) (Sh₂ : M₂ ⥤ D₂) [Sh₂.Faithful]
    (Pu : M₁ ⥤ M₂) (Ld : D₁ ⥤ D₂)
    {LX₁ LY₁ : M₁} {LX₂ LY₂ : M₂}
    {DX₁ DY₁ : D₁} {DX₂ DY₂ : D₂}
    (iDer : Ld.obj DX₁ ≅ DX₂) (jDer : Ld.obj DY₁ ≅ DY₂)
    (triX : Pu.obj LX₁ ≅ LX₂) (triY : Pu.obj LY₁ ≅ LY₂)
    (σXW : DX₁ ⟶ Sh₁.obj LX₁) (σYW : DY₁ ⟶ Sh₁.obj LY₁)
    (σXV : DX₂ ⟶ Sh₂.obj LX₂) (hσXV : IsIso σXV) (σYV : DY₂ ⟶ Sh₂.obj LY₂)
    (σuX : Ld.obj (Sh₁.obj LX₁) ⟶ Sh₂.obj (Pu.obj LX₁))
    (σuY : Ld.obj (Sh₁.obj LY₁) ⟶ Sh₂.obj (Pu.obj LY₁))
    (sW : DX₁ ⟶ DY₁) (sV : DX₂ ⟶ DY₂)
    (ΦW : LX₁ ⟶ LY₁) (ΦV : LX₂ ⟶ LY₂)
    (hiSingle : iDer.hom ≫ σXV = Ld.map σXW ≫ σuX ≫ Sh₂.map triX.hom)
    (hjSingle : jDer.hom ≫ σYV = Ld.map σYW ≫ σuY ≫ Sh₂.map triY.hom)
    (hnatΦ : σuX ≫ Sh₂.map (Pu.map ΦW) = Ld.map (Sh₁.map ΦW) ≫ σuY)
    (hratW : σXW ≫ Sh₁.map ΦW = sW ≫ σYW)
    (hratV : σXV ≫ Sh₂.map ΦV = sV ≫ σYV)
    (hsh : iDer.inv ≫ Ld.map sW ≫ jDer.hom = sV) :
    Pu.map ΦW ≫ triY.hom = triX.hom ≫ ΦV := by
  have hsh' : Ld.map sW ≫ jDer.hom = iDer.hom ≫ sV := by
    rw [← hsh, Iso.hom_inv_id_assoc]
  have hinv_eq : triX.inv ≫ Pu.map ΦW ≫ triY.hom = ΦV := by
    apply Sh₂.map_injective
    haveI : IsIso σXV := hσXV
    apply (cancel_epi σXV).mp
    apply (cancel_epi iDer.hom).mp
    rw [← Category.assoc iDer.hom σXV, ← Category.assoc iDer.hom σXV]
    calc
      (iDer.hom ≫ σXV) ≫ Sh₂.map (triX.inv ≫ Pu.map ΦW ≫ triY.hom)
          = (Ld.map σXW ≫ σuX ≫ Sh₂.map triX.hom) ≫
              Sh₂.map triX.inv ≫ Sh₂.map (Pu.map ΦW) ≫ Sh₂.map triY.hom := by
            rw [hiSingle]; simp only [Functor.map_comp, Category.assoc]
      _ = Ld.map σXW ≫ (σuX ≫ Sh₂.map (Pu.map ΦW)) ≫ Sh₂.map triY.hom := by
            simp only [Category.assoc]
            rw [← Sh₂.map_comp_assoc, Iso.hom_inv_id, Sh₂.map_id, Category.id_comp]
      _ = Ld.map (σXW ≫ Sh₁.map ΦW) ≫ σuY ≫ Sh₂.map triY.hom := by
            rw [hnatΦ, Functor.map_comp, Category.assoc, Category.assoc]
      _ = (Ld.map sW ≫ jDer.hom) ≫ σYV := by
            rw [hratW, Functor.map_comp, Category.assoc, ← hjSingle, ← Category.assoc]
      _ = iDer.hom ≫ (sV ≫ σYV) := by
            rw [hsh', Category.assoc]
      _ = (iDer.hom ≫ σXV) ≫ Sh₂.map ΦV := by
            rw [← hratV, Category.assoc]
  rw [← hinv_eq, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private theorem chart_paste_finish.{uM, vM}
    {M₁ : Type uM} [Category.{vM} M₁] {M₂ : Type uM} [Category.{vM} M₂]
    (Pu : M₁ ⥤ M₂)
    {A₁ B₁ C₁ : M₁} {A₂ B₂ C₂ : M₂}
    (cW_hom : A₁ ⟶ B₁) (cW_inv : B₁ ⟶ A₁)
    (hcW : cW_hom ≫ cW_inv = 𝟙 A₁) (hcW' : cW_inv ≫ cW_hom = 𝟙 B₁)
    (cV_hom : A₂ ⟶ B₂) (cV_inv : B₂ ⟶ A₂) (hcV : cV_hom ≫ cV_inv = 𝟙 A₂)
    (triX_hom : Pu.obj A₁ ⟶ A₂)
    (triY_B_hom : Pu.obj B₁ ⟶ B₂) (triY_B_inv : B₂ ⟶ Pu.obj B₁)
    (htriY : triY_B_inv ≫ triY_B_hom = 𝟙 B₂)
    (triY_C_hom : Pu.obj C₁ ⟶ C₂)
    (ΦW : A₁ ⟶ C₁) (ΦV : A₂ ⟶ C₂)
    (hΦ : Pu.map ΦW ≫ triY_C_hom = triX_hom ≫ ΦV)
    (hpaste : triX_hom ≫ cV_hom = Pu.map cW_hom ≫ triY_B_hom) :
    triY_B_inv ≫ Pu.map (cW_inv ≫ ΦW) ≫ triY_C_hom = cV_inv ≫ ΦV := by
  have hΦW : ΦW = cW_hom ≫ cW_inv ≫ ΦW := by rw [← Category.assoc, hcW, Category.id_comp]
  have hΦV : ΦV = cV_hom ≫ cV_inv ≫ ΦV := by rw [← Category.assoc, hcV, Category.id_comp]
  rw [hΦW, hΦV, Functor.map_comp, Category.assoc, ← Category.assoc triX_hom, hpaste,
    Category.assoc] at hΦ
  have hcancel : Pu.map (cW_inv ≫ ΦW) ≫ triY_C_hom = triY_B_hom ≫ cV_inv ≫ ΦV := by
    have h1 := congrArg (Pu.map cW_inv ≫ ·) hΦ
    rw [← Category.assoc, ← Pu.map_comp, hcW', Pu.map_id, Category.id_comp,
      ← Category.assoc, ← Pu.map_comp, hcW', Pu.map_id, Category.id_comp] at h1
    exact h1
  rw [hcancel, ← Category.assoc, htriY, Category.id_comp]

private theorem lineOnCompositeChart_comp_inv_eq
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {hY : IsDeligneMumford Y} {hT : IsDeligneMumford T}
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (Z : NodalSchemeChart p)
    (outerZ : Square[(schemeStack Z.curve).toSchPseudofunctor;
      Z.toCurve.vcomp k, schemeStackMap Z.family; f, Z.toBase.vcomp a]) :
    D.lineOnCompositeChart Z outerZ ≫ (D'.data.chart Z).line.inv =
      compositeChartLineHom D D' Z (Z.toBase.vcomp a) (Z.toCurve.vcomp k) outerZ := by
  rw [NodalTraceDescent.lineOnCompositeChart_def]
  rfl

private theorem nodalSquareLine_overlap_phi
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {p : StackInGroupoids.Hom Y T}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    {W V : NodalSchemeChart p} (r : NodalChartRefinement W V)
    (aW : StackInGroupoids.Hom (schemeStack W.base) S)
    (xW : StackInGroupoids.Hom (schemeStack W.curve) X)
    (aV : StackInGroupoids.Hom (schemeStack V.base) S)
    (xV : StackInGroupoids.Hom (schemeStack V.curve) X)
    (outerW : Square[(schemeStack W.curve).toSchPseudofunctor;
      xW, schemeStackMap W.family; f, aW])
    (outerV : Square[(schemeStack V.curve).toSchPseudofunctor;
      xV, schemeStackMap V.family; f, aV])
    (s : NodalChartRefinement (f := f)
      ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve, aW, xW, W.family, W.prestable, outerW⟩
      ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, aV, xV, V.family, V.prestable, outerV⟩)
    (hsBase : s.baseMap = r.baseMap) (hsCurve : s.curveMap = r.curveMap)
    (cc : Cell(schemeStack V.curve, X; (schemeStackMap r.curveMap).vcomp xW, xV))
    (hsCC : HEq s.curveCell cc) :
    (P(E[schemeStackMap r.curveMap, DM[W.curve], DM[V.curve]])).map
        (compositeChartLineHom D D' W aW xW outerW) ≫
        (((etaleModuleCompIso W.toCurve (schemeStackMap r.curveMap) hY
          (DM[W.curve]) (DM[V.curve])).symm ≪≫
          etaleModuleTwoIso r.curveCell hY (DM[V.curve])).hom.app D'.data.line) =
      (((etaleModuleCompIso xW (schemeStackMap r.curveMap) hX
          (DM[W.curve]) (DM[V.curve])).symm ≪≫
          etaleModuleTwoIso cc hX (DM[V.curve])).hom.app D.data.line) ≫
        compositeChartLineHom D D' V aV xV outerV := by
  have hratW := nodalSquareChartRatio_single hX hS hY hT D D' W aW xW outerW
  have hratV := nodalSquareChartRatio_single hX hS hY hT D D' V aV xV outerV
  have hsh := nodalShiftedOverlap_wrapped D D' r aW xW aV xV outerW outerV s hsBase hsCurve cc hsCC
  refine chart_overlap_chase.{u + 2, u + 1, u + 2, u + 1}
    (Shift[schemeStack W.curve]) (Shift[schemeStack V.curve])
    (modulePullback (structureSheafCommRing (schemeStack W.curve).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V.curve).toSchPseudofunctor)
      E[schemeStackMap r.curveMap, DM[W.curve], DM[V.curve]])
    (ringedToposTotalLeftPullback (structureSheafCommRing (schemeStack W.curve).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V.curve).toSchPseudofunctor)
      E[schemeStackMap r.curveMap, DM[W.curve], DM[V.curve]])
    ((dmEtaleDerivedTriangleComparison xW (schemeStackMap r.curveMap) xV cc
      (DM[W.curve]) hX (DM[V.curve])).app ((Shift[X]).obj D.data.line))
    ((dmEtaleDerivedTriangleComparison W.toCurve (schemeStackMap r.curveMap) V.toCurve
      r.curveCell (DM[W.curve]) hY (DM[V.curve])).app ((Shift[Y]).obj D'.data.line))
    (((etaleModuleCompIso xW (schemeStackMap r.curveMap) hX
      (DM[W.curve]) (DM[V.curve])).symm ≪≫ etaleModuleTwoIso cc hX (DM[V.curve])).app D.data.line)
    (((etaleModuleCompIso W.toCurve (schemeStackMap r.curveMap) hY
      (DM[W.curve]) (DM[V.curve])).symm ≪≫ etaleModuleTwoIso r.curveCell hY (DM[V.curve])).app
      D'.data.line)
    (ringedToposSinglePullbackComparison E[xW, hX, DM[W.curve]] (-1) D.data.line)
    (ringedToposSinglePullbackComparison E[W.toCurve, hY, DM[W.curve]] (-1) D'.data.line)
    (ringedToposSinglePullbackComparison E[xV, hX, DM[V.curve]] (-1) D.data.line)
    hratV.1
    (ringedToposSinglePullbackComparison E[V.toCurve, hY, DM[V.curve]] (-1) D'.data.line)
    (ringedToposSinglePullbackComparison E[schemeStackMap r.curveMap, DM[W.curve], DM[V.curve]]
      (-1) ((P(E[xW, hX, DM[W.curve]])).obj D.data.line))
    (ringedToposSinglePullbackComparison E[schemeStackMap r.curveMap, DM[W.curve], DM[V.curve]]
      (-1) ((P(E[W.toCurve, hY, DM[W.curve]])).obj D'.data.line))
    (compositeChartShiftedHom D D' W aW xW outerW)
    (compositeChartShiftedHom D D' V aV xV outerV)
    (compositeChartLineHom D D' W aW xW outerW)
    (compositeChartLineHom D D' V aV xV outerV)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact dmEtaleDerivedTriangleComparison_single xW (schemeStackMap r.curveMap) xV cc
      hX (DM[W.curve]) (DM[V.curve]) D.data.line
  · exact dmEtaleDerivedTriangleComparison_single W.toCurve (schemeStackMap r.curveMap) V.toCurve
      r.curveCell hY (DM[W.curve]) (DM[V.curve]) D'.data.line
  · exact (HodgeAtoms.Stack.ringedToposSinglePullbackComparison_naturality
      E[schemeStackMap r.curveMap, DM[W.curve], DM[V.curve]] (-1)
      (compositeChartLineHom D D' W aW xW outerW)).symm
  · exact hratW.2.2
  · exact hratV.2.2
  · exact hsh

set_option backward.isDefEq.respectTransparency true in
/-- Compatibility of the chart-level base-change line isomorphisms along any refinement
`r : NodalChartRefinement W V` of target charts. -/
theorem nodalSquareLine_refinement_compat
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    {W V : NodalSchemeChart p} (r : NodalChartRefinement W V)
    (outerW : Square[(schemeStack W.curve).toSchPseudofunctor;
      W.toCurve.vcomp k, schemeStackMap W.family; f, W.toBase.vcomp a])
    (outerV : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a])
    (houterW : cartesianSquareCell outerW = (@asIso _ _ _ _ (Bicategory.rightAdjointSquare.hcomp
        (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell W.cartesian).hom)
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell W.cartesian).hom)))
    (houterV : cartesianSquareCell outerV = (@asIso _ _ _ _ (Bicategory.rightAdjointSquare.hcomp
        (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom))) :
    (((etaleModuleCompIso W.toCurve (schemeStackMap r.curveMap) hY (DM[W.curve])
        (DM[V.curve])).symm ≪≫
        etaleModuleTwoIso r.curveCell hY (DM[V.curve])).inv.app
          ((P(E[k, hX, hY])).obj D.data.line)) ≫
      (P(E[schemeStackMap r.curveMap, DM[W.curve], DM[V.curve]])).map
        ((etaleModuleCompIso k W.toCurve hX hY (DM[W.curve])).inv.app D.data.line ≫
          D.lineOnCompositeChart W outerW ≫ (D'.data.chart W).line.inv) ≫
      (((etaleModuleCompIso W.toCurve (schemeStackMap r.curveMap) hY (DM[W.curve])
        (DM[V.curve])).symm ≪≫
        etaleModuleTwoIso r.curveCell hY (DM[V.curve])).hom.app D'.data.line) =
    (etaleModuleCompIso k V.toCurve hX hY (DM[V.curve])).inv.app D.data.line ≫
      D.lineOnCompositeChart V outerV ≫ (D'.data.chart V).line.inv := by
  obtain ⟨s, hsBase, hsCurve, hsCC, -⟩ :=
    nodalPastedRefinement (sq := sq) (r := r) (U := outerW) (U' := outerV)
      (congrArg Iso.hom houterW) (congrArg Iso.hom houterV)
  have hΦ := nodalSquareLine_overlap_phi (hX := hX) (hS := hS) (hY := hY) (hT := hT)
    (D := D) (D' := D') (r := r)
    (aW := W.toBase.vcomp a) (xW := W.toCurve.vcomp k)
    (aV := V.toBase.vcomp a) (xV := V.toCurve.vcomp k)
    (outerW := outerW) (outerV := outerV) (s := s)
    hsBase hsCurve
    ((Pseudofunctor.StrongTrans.associator (schemeStackMap r.curveMap) W.toCurve k).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) r.curveCell k)
    hsCC
  have hpaste' := nodalSquareLine_pasted_comp
    (Z₁ := schemeStack W.curve) (Z₂ := schemeStack V.curve) hX hY
    (DM[W.curve]) (DM[V.curve])
    k W.toCurve V.toCurve (schemeStackMap r.curveMap) r.curveCell D.data.line
  rw [lineOnCompositeChart_comp_inv_eq (D := D) (D' := D') (Z := W) (outerZ := outerW),
    lineOnCompositeChart_comp_inv_eq (D := D) (D' := D') (Z := V) (outerZ := outerV)]
  refine chart_paste_finish.{u + 2, u + 1}
    (modulePullback (structureSheafCommRing (schemeStack W.curve).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V.curve).toSchPseudofunctor)
      E[schemeStackMap r.curveMap, DM[W.curve], DM[V.curve]])
    ((etaleModuleCompIso k W.toCurve hX hY (DM[W.curve])).hom.app D.data.line)
    ((etaleModuleCompIso k W.toCurve hX hY (DM[W.curve])).inv.app D.data.line)
    ((etaleModuleCompIso k W.toCurve hX hY (DM[W.curve])).hom_inv_id_app D.data.line)
    ((etaleModuleCompIso k W.toCurve hX hY (DM[W.curve])).inv_hom_id_app D.data.line)
    ((etaleModuleCompIso k V.toCurve hX hY (DM[V.curve])).hom.app D.data.line)
    ((etaleModuleCompIso k V.toCurve hX hY (DM[V.curve])).inv.app D.data.line)
    ((etaleModuleCompIso k V.toCurve hX hY (DM[V.curve])).hom_inv_id_app D.data.line)
    (((etaleModuleCompIso (W.toCurve.vcomp k) (schemeStackMap r.curveMap) hX
      (DM[W.curve]) (DM[V.curve])).symm ≪≫
        etaleModuleTwoIso
          ((Pseudofunctor.StrongTrans.associator (schemeStackMap r.curveMap) W.toCurve k).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) r.curveCell k)
          hX (DM[V.curve])).hom.app D.data.line)
    (((etaleModuleCompIso W.toCurve (schemeStackMap r.curveMap) hY
      (DM[W.curve]) (DM[V.curve])).symm ≪≫
        etaleModuleTwoIso r.curveCell hY (DM[V.curve])).hom.app ((P(E[k, hX, hY])).obj D.data.line))
    (((etaleModuleCompIso W.toCurve (schemeStackMap r.curveMap) hY
      (DM[W.curve]) (DM[V.curve])).symm ≪≫
        etaleModuleTwoIso r.curveCell hY (DM[V.curve])).inv.app ((P(E[k, hX, hY])).obj D.data.line))
    ((((etaleModuleCompIso W.toCurve (schemeStackMap r.curveMap) hY
      (DM[W.curve]) (DM[V.curve])).symm ≪≫
        etaleModuleTwoIso r.curveCell hY (DM[V.curve])).inv_hom_id_app ((P(E[k, hX, hY])).obj D.data.line)))
    (((etaleModuleCompIso W.toCurve (schemeStackMap r.curveMap) hY
      (DM[W.curve]) (DM[V.curve])).symm ≪≫
        etaleModuleTwoIso r.curveCell hY (DM[V.curve])).hom.app D'.data.line)
    (compositeChartLineHom D D' W (W.toBase.vcomp a) (W.toCurve.vcomp k) outerW)
    (compositeChartLineHom D D' V (V.toBase.vcomp a) (V.toCurve.vcomp k) outerV)
    ?_ ?_
  · exact hΦ
  · exact hpaste'

end HodgeAtoms
