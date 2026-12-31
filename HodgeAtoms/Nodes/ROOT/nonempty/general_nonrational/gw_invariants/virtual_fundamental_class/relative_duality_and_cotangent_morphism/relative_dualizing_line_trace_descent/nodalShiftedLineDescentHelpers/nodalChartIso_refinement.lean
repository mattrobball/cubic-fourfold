module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.testCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineAtTest_compat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalChartTest_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.overBridge
import StacksFrontier.Topology.Sheaves.Cohomology.LocallyConcentratedFormality

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


private theorem schemeEtaleCover_ext {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {ι : Type u} {Z : ι → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (hc : (etaleTopology Y.toSchPseudofunctor).CoversTop Z)
    {L M : Mod[Y]} {a b : L ⟶ M}
    (h : ∀ i, (P(E[(Z i).v,hY,algebraicSpace_isDeligneMumford (Z i).V])).map a =
      (P(E[(Z i).v,hY,algebraicSpace_isDeligneMumford (Z i).V])).map b) : a = b := by
  apply Stacks.SheafOfModules.hom_ext_of_coversTop hc
  intro i
  have hi := congrArg (etalePullbackHomToOverHom hY (Z i) (L := L) (M := M)) (h i)
  rw [etalePullbackHomToOverHom_map, etalePullbackHomToOverHom_map] at hi
  exact hi

private theorem nodalChartTest_global {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {τ : NodalLineTransitions f}
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    (A : NodalLineAtlas hX τ) (U V : NodalSchemeChart f)
    (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj A.line ≅ U.etaleLine)
    (b' : (P(E[V.toCurve,hX,DM[V.curve]])).obj A.line ≅ V.etaleLine)
    (hb : nodalChartAgrees A U b) (hb' : nodalChartAgrees A V b')
    {T : Scheme.{u}} (k : T ⟶ U.curve) (l : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve, (schemeStackMap l).vcomp V.toCurve))
    :
    nodalLineAtTest hX A.line U b k ≫ (τ.trans U V T k l e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app A.line ≫ nodalLineAtTest hX A.line V b' l := by
  obtain ⟨W, v, hv, hc, h⟩ := nodalChartTestCover hS hf ((schemeStackMap l).vcomp V.toCurve)
  apply schemeEtaleCover_ext (Y := schemeStack T) DM[T] hc
  intro i
  apply (nodalLineAtTest_compat_pullback hX τ A.line U V b b' T k l e (v i)).mpr
  obtain ⟨Z, m, ha, he, ⟨d⟩⟩ := h i
  let μ : Cell(schemeStack (W i), schemeStack V.curve; schemeStackMap (v i ≫ l),
      (schemeStackMap (v i)).vcomp (schemeStackMap l)) := eqToIso (schemeStackMap_comp_eq (v i) l)
  exact nodalChartTest_local A U V b b' hb hb' _ _ _ Z ha he m
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ V.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap (v i)) (schemeStackMap l) V.toCurve ≪≫ d)

private theorem nodalChartTest_finish {C : Type*} [Category C]
    {A B D E F G H : C} (i : A ≅ B) (c : A ⟶ D) (u : D ⟶ E) (w : E ⟶ H)
    (v : B ⟶ H) (t : A ⟶ E) (d : E ⟶ F) (j : A ⟶ G) (s : G ⟶ F) (a : F ⟶ H)
    (ht : t = c ≫ u) (he : t ≫ d = j ≫ s) (hd : d ≫ a = w)
    (hj : j ≫ s ≫ a = i.hom ≫ v) :
    i.inv ≫ c ≫ u ≫ w = v := by
  apply (Iso.inv_comp_eq i).mpr
  rw [← hd, ← Category.assoc c, ← ht, ← Category.assoc, he, Category.assoc, hj]

/-- Two comparisons agreeing with the atlas respect the refinement between them. -/
theorem nodalChartIso_refinement
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    {τ : NodalLineTransitions f} (A : NodalLineAtlas hX τ)
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V)
    (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj A.line ≅ U.etaleLine)
    (b' : (P(E[V.toCurve,hX,DM[V.curve]])).obj A.line ≅ V.etaleLine)
    (hb : nodalChartAgrees A U b) (hb' : nodalChartAgrees A V b') :
    letI := U.prestable
    letI := V.prestable
    let k := r.curveMap
    let kE := E[schemeStackMap k,DM[U.curve],DM[V.curve]]
    (etaleModuleTwoIso r.curveCell hX (DM[V.curve])).inv.app A.line ≫
      (etaleModuleCompIso U.toCurve (schemeStackMap k) hX (DM[U.curve]) (DM[V.curve])).hom.app A.line ≫
      (P(kE)).map b.hom ≫ (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom =
      b'.hom := by
  intro k kE
  let δ := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack V.curve).toSchPseudofunctor)
      (G := (schemeStack V.curve).toSchPseudofunctor)) _ _ (schemeStackMap_id_eq V.curve)
  let e := r.curveCell ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) V.toCurve).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V.curve).toSchPseudofunctor)
        (G := (schemeStack V.curve).toSchPseudofunctor)) _ _ (schemeStackMap_id_eq V.curve).symm) V.toCurve
  let η := (etaleModuleTwoIso δ DM[V.curve] DM[V.curve]).hom.app V.etaleLine ≫
    (etaleModuleIdIso (schemeStack V.curve) DM[V.curve]).hom.app V.etaleLine
  exact nodalChartTest_finish ((etaleModuleTwoIso r.curveCell hX DM[V.curve]).app A.line)
    _ _ _ _ _ _ _ _ η (nodalLineAtTest_def hX A.line U b k)
    (nodalChartTest_global hS hf A U V b b' hb hb' k (𝟙 V.curve) e)
    (τ.refinement r) (nodalChartTest_unit hX A.line V b' r.curveCell)

end HodgeAtoms
