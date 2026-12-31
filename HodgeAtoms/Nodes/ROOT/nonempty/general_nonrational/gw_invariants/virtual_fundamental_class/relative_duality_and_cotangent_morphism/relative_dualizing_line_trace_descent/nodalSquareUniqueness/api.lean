module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalPastedOuterSquare.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalTraceUnique
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p


/-- Uniqueness of a nodal trace datum says: for every other datum there is a unique
line isomorphism preserving all chart line identifications and carrying the trace. -/
theorem nodalTraceUnique_iff
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceData f hX hS tr) :
    nodalTraceUnique D ↔
      ∀ D' : NodalTraceData f hX hS tr,
        ∃! b : D.line ≅ D'.line,
          (∀ U : NodalSchemeChart f,
            (P(E[U.toCurve,hX,DM[U.curve]])).mapIso b ≪≫ (D'.chart U).line =
              (D.chart U).line) ∧
          (R(E[f,hS,hX])).map ((Shift[X]).map b.hom) ≫ D'.trace = D.trace := by
  rfl


/-- The line base-change-on-chart predicate says: when the outer square's cell is the
horizontal pasting of the two cells, the composite line identification equals the
identification on the composite chart. -/
theorem NodalTraceDescent.lineBaseChangeOnChart_iff
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {hY : IsDeligneMumford Y} {hT : IsDeligneMumford T}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (D' : NodalTraceDescent p hY hT tr) (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (b : (P(E[k,hX,hY])).obj D.data.line ≅ D'.data.line)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]) :
    D.lineBaseChangeOnChart D' sq b V outer ↔
      cartesianSquareCell outer = (@asIso _ _ _ _ (Bicategory.rightAdjointSquare.hcomp
          (B := SchPseudofunctor.{u})
          (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)
        (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
          (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)) →
      (etaleModuleCompIso k V.toCurve hX hY (DM[V.curve])).hom.app D.data.line ≫
          (modulePullback (Oet[Y]) (Oet[schemeStack V.curve])
            (Stack.inducedEtaleRingedToposMorphism V.toCurve hY (DM[V.curve]))).map b.hom ≫
            (D'.data.chart V).line.hom =
        D.lineOnCompositeChart V outer := by
  rfl


/-- The nodal cartesian trace base-change map is the derived comparison of the square
followed by the derived direct image of the shifted line pullback. -/
theorem nodalCartesianTraceBaseChange_def
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {hY : IsDeligneMumford Y} {hT : IsDeligneMumford T}
    (M : Mod[X]) (N : Mod[Y])
    (β : (P(E[k,hX,hY])).obj M ⟶ N) :
    nodalCartesianTraceBaseChange sq M N β =
      nodalCartesianDerivedComparison sq hX hS hY hT ((Shift[X]).obj M) ≫
        (R(E[p,hT,hY])).map (shiftedLinePullback E[k,hX,hY] M N β) := by
  rfl

/-- The nodal cartesian trace base-change map for a composite pullback map is the
trace base-change map for the first map followed by the derived direct image of the
shifted second map. -/
theorem nodalCartesianTraceBaseChange_comp
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {M : Mod[X]} {N : Mod[Y]} (β₁ : (P(E[k,hX,hY])).obj M ⟶ N) {Z : Mod[Y]}
    (β₂ : N ⟶ Z) :
    nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT) sq M Z (β₁ ≫ β₂) =
      nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT) sq M N β₁ ≫
        (R(E[p,hT,hY])).map ((Shift[Y]).map β₂) := by
  rw [nodalCartesianTraceBaseChange_def, nodalCartesianTraceBaseChange_def]
  simp only [shiftedLinePullback_def, CategoryTheory.Functor.map_comp, Category.assoc]

/-- Uniqueness of the line base-change isomorphism for a square: any two
isomorphisms satisfying the chart condition (for pasted outer squares) and
the derived trace equation are equal, provided the trace base-change map of
the first is an isomorphism. This applies `D'.unique` to `D'.data` itself. -/
theorem nodalLineBaseChangeUniqueOfChartTrace
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (D' : NodalTraceDescent p hY hT tr)
    (b b' : (P(E[k,hX,hY])).obj D.data.line ≅ D'.data.line)
    (hbchart : ∀ (V : NodalSchemeChart p)
      (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
        V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]),
      D.lineBaseChangeOnChart D' sq b V outer)
    (hbtr : nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
        sq D.data.line D'.data.line b.hom ≫ D'.data.trace =
      (L(E[a,hS,hT])).map D.data.trace ≫ etaleStructureSheafPullback a hS hT)
    (hisob : IsIso (nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY)
      (hT := hT) sq D.data.line D'.data.line b.hom))
    (hb'chart : ∀ (V : NodalSchemeChart p)
      (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
        V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]),
      D.lineBaseChangeOnChart D' sq b' V outer)
    (hb'tr : nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
        sq D.data.line D'.data.line b'.hom ≫ D'.data.trace =
      (L(E[a,hS,hT])).map D.data.trace ≫ etaleStructureSheafPullback a hS hT) :
    b' = b := by
  have : IsIso (nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY)
      (hT := hT) sq D.data.line D'.data.line b.hom) := hisob
  obtain ⟨u, hu, huuniq⟩ := ((nodalTraceUnique_iff D'.data).mp D'.unique) D'.data
  have hwchart : ∀ U : NodalSchemeChart p,
      (P(E[U.toCurve,hY,DM[U.curve]])).mapIso (b.symm ≪≫ b') ≪≫
          (D'.data.chart U).line =
        (D'.data.chart U).line := by
    intro U
    obtain ⟨outer, houter⟩ := nodalPastedOuterSquare sq U
    have hbU := (NodalTraceDescent.lineBaseChangeOnChart_iff D D' sq b U outer).mp
      (hbchart U outer) houter
    have hb'U := (NodalTraceDescent.lineBaseChangeOnChart_iff D D' sq b' U outer).mp
      (hb'chart U outer) houter
    have hcancel : (P(E[U.toCurve,hY,DM[U.curve]])).map b.hom ≫
          (D'.data.chart U).line.hom =
        (P(E[U.toCurve,hY,DM[U.curve]])).map b'.hom ≫
          (D'.data.chart U).line.hom :=
      (cancel_epi ((etaleModuleCompIso k U.toCurve hX hY (DM[U.curve])).hom.app
        D.data.line)).mp (hbU.trans hb'U.symm)
    apply Iso.ext
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [CategoryTheory.Functor.map_comp, Category.assoc, ← hcancel, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hwtrace : (R(E[p,hT,hY])).map ((Shift[Y]).map (b.symm ≪≫ b').hom) ≫
        D'.data.trace =
      D'.data.trace := by
    have hbb : b.hom ≫ (b.symm ≪≫ b').hom = b'.hom := by
      simp only [Iso.trans_hom, Iso.symm_hom]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have hcomp : nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY)
          (hT := hT) sq D.data.line D'.data.line b'.hom =
        nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
          sq D.data.line D'.data.line b.hom ≫
          (R(E[p,hT,hY])).map ((Shift[Y]).map (b.symm ≪≫ b').hom) := by
      rw [← hbb]
      exact nodalCartesianTraceBaseChange_comp sq hX hS hY hT b.hom
        (b.symm ≪≫ b').hom
    apply (cancel_epi (nodalCartesianTraceBaseChange (hX := hX) (hS := hS)
      (hY := hY) (hT := hT) sq D.data.line D'.data.line b.hom)).mp
    erw [← Category.assoc, ← hcomp, hb'tr, hbtr]
  have hreflchart : ∀ U : NodalSchemeChart p,
      (P(E[U.toCurve,hY,DM[U.curve]])).mapIso (Iso.refl _) ≪≫
          (D'.data.chart U).line =
        (D'.data.chart U).line := by
    intro U
    simp
  have hrefltrace : (R(E[p,hT,hY])).map ((Shift[Y]).map (Iso.refl _).hom) ≫
        D'.data.trace =
      D'.data.trace := by
    simp
    exact Category.id_comp _
  have hwb : b.symm ≪≫ b' = Iso.refl _ :=
    (huuniq _ ⟨hwchart, hwtrace⟩).trans (huuniq _ ⟨hreflchart, hrefltrace⟩).symm
  have hhom : b.inv ≫ b'.hom = 𝟙 D'.data.line := by
    have h := congrArg Iso.hom hwb
    simpa using h
  have h2 : b.hom ≫ (b.inv ≫ b'.hom) = b.hom := by
    rw [hhom, Category.comp_id]
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h2
  exact Iso.ext h2


end HodgeAtoms
