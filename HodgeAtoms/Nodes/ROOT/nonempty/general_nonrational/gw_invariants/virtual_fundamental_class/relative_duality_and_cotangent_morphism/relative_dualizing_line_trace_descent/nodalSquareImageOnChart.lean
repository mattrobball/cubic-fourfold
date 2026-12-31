module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleTrace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineOnCompositeChart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.isNormalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.normalizedLine.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalPastedOuterSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareUniqueness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.structure_sheaf_pullback_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.chart_projections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.hcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId
import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit.api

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

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "ωs[" p "]" =>
  schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)


local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))

/-- The derived triangle comparison attached to a reflexive 2-cell is the inverse of the
selected derived pullback composition isomorphism. -/
private theorem nodalDerivedTriangleComparison_refl_aux
    {X Y Z : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom Y X) (i : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    dmEtaleDerivedTriangleComparison k i (i.vcomp k) (Iso.refl _) hY hX hZ =
      (dmDerivedPullbackCompIso k i hX hY hZ).symm := by
  have hTwo : dmEtaleDerivedTwoMorphism hX hZ
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (i.vcomp k)) = Iso.refl _ := by
    have h := dmEtaleDerivedPullbackVerticalComposition hX hZ
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (i.vcomp k))
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (i.vcomp k))
    simp only [Iso.trans_refl] at h
    have h2 := congrArg (fun j => j ≪≫
      (dmEtaleDerivedTwoMorphism hX hZ
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (i.vcomp k))).symm) h
    rw [Iso.self_symm_id, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at h2
    exact h2.symm
  rw [dmEtaleDerivedTriangleComparison_eq, hTwo, Iso.trans_refl]
  obtain ⟨-, -, -, -, -, -, -, hCompEq⟩ :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  rw [hCompEq]

/-- Shifted line pullbacks paste along composable morphisms of Deligne–Mumford stacks
via the derived triangle comparison when the underlying module maps paste via
`etaleModuleCompIso`. -/
private theorem shiftedLinePullback_paste_aux
    {X Y Z : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom Y X) (i : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {M : Mod[X]} {N : Mod[Y]} {L : Mod[Z]}
    (β : (P(E[k,hX,hY])).obj M ⟶ N)
    (γ : (P(E[i,hY,hZ])).obj N ⟶ L)
    (δ : (P(E[i.vcomp k,hX,hZ])).obj M ⟶ L)
    (h : (etaleModuleCompIso k i hX hY hZ).hom.app M ≫ (P(E[i,hY,hZ])).map β ≫ γ = δ) :
    (dmEtaleDerivedTriangleComparison k i (i.vcomp k) (Iso.refl _) hY hX hZ).inv.app
        ((Shift[X]).obj M) ≫
      (L(E[i,hY,hZ])).map (shiftedLinePullback E[k,hX,hY] M N β) ≫
      shiftedLinePullback E[i,hY,hZ] N L γ =
    shiftedLinePullback E[i.vcomp k,hX,hZ] M L δ := by
  have : (P(E[k,hX,hY])).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ E[k,hX,hY]).choose
  have : Functor.HasLeftDerivedFunctor
      ((P(E[k,hX,hY])).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ E[k,hX,hY]).choose_spec.2
  have : (P(E[i,hY,hZ])).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ E[i,hY,hZ]).choose
  have : Functor.HasLeftDerivedFunctor
      ((P(E[i,hY,hZ])).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ E[i,hY,hZ]).choose_spec.2
  have : (P(Sheaf.RingedToposMorphism.comp E[k,hX,hY] E[i,hY,hZ])).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (Sheaf.RingedToposMorphism.comp E[k,hX,hY] E[i,hY,hZ])).choose
  have : Functor.HasLeftDerivedFunctor
      ((P(Sheaf.RingedToposMorphism.comp E[k,hX,hY] E[i,hY,hZ])).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (Sheaf.RingedToposMorphism.comp E[k,hX,hY] E[i,hY,hZ])).choose_spec.2
  have : (P(E[i.vcomp k,hX,hZ])).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      E[i.vcomp k,hX,hZ]).choose
  have : Functor.HasLeftDerivedFunctor
      ((P(E[i.vcomp k,hX,hZ])).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      E[i.vcomp k,hX,hZ]).choose_spec.2
  rw [shiftedLinePullback_def.{u + 1} E[k,hX,hY] M N β,
    shiftedLinePullback_def.{u + 1} E[i,hY,hZ] N L γ,
    shiftedLinePullback_def.{u + 1} E[i.vcomp k,hX,hZ] M L δ]
  simp only [Functor.map_comp, nodalDerivedTriangleComparison_refl_aux k i hX hY hZ,
    Iso.symm_inv, dmDerivedPullbackCompIso_eq, Iso.trans_hom, NatTrans.comp_app,
    Category.assoc]
  rw [reassoc_of% (ringedToposSinglePullbackComparison_naturality E[i,hY,hZ] (-1) β)]
  rw [← (Shift[Z]).map_comp]
  let ψh := (P(E[i,hY,hZ])).map β ≫ γ
  rw [← ringedToposSinglePullbackComparison_comp E[k,hX,hY] E[i,hY,hZ] (-1) M ψh]
  rw [ringedToposSinglePullbackComparison_two
    (etaleRingedToposCompositionIso k i hX hY hZ) (-1) M
    ((CategoryTheory.Sheaf.modulePullbackCompIso.{u + 1} E[k,hX,hY] E[i,hY,hZ]).hom.app M ≫ ψh)]
  simp only [ψh, ← Category.assoc]
  rw [← etaleModuleCompIso_hom_app k i hX hY hZ M]
  simp only [Category.assoc, h]

/-- On a pasted outer chart, the shifted line pullback along `k` and the target chart's shifted
comparison paste along the derived triangle comparison to the composite chart's shifted
comparison. -/
private theorem nodalSquareImageOnChart_shifted_aux (tr : SchemeNodalTraceFamily.{u})
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (b : (P(E[k,hX,hY])).obj D.data.line ≅ D'.data.line)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a])
    (hcell : cartesianSquareCell outer = (@asIso _ _ _ _ (Bicategory.rightAdjointSquare.hcomp
        (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)))
    (hbV0 : D.lineBaseChangeOnChart D' sq b V outer) :
    (dmEtaleDerivedTriangleComparison k V.toCurve (V.toCurve.vcomp k) (Iso.refl _)
        hY hX (DM[V.curve])).inv.app ((Shift[X]).obj D.data.line) ≫
      L(E[V.toCurve,hY,DM[V.curve]]).map (shiftedLinePullback E[k,hX,hY] D.data.line
        D'.data.line b.hom) ≫ (D'.data.chart V).shifted.hom =
        (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
          V.toCurve.vcomp k, V.family, V.prestable, outer⟩).shifted.hom := by
  have : PrestableFamily V.family := V.prestable
  have hUn := (NodalTraceChartComparison.normalizedLine_iff
    (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
      V.toCurve.vcomp k, V.family, V.prestable, outer⟩)).mp
    (NodalTraceChartComparison.isNormalized_normalizedLine
      (D.data.normalizedChart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve,
        V.toBase.vcomp a, V.toCurve.vcomp k, V.family, V.prestable, outer⟩))
  dsimp only at hUn
  have hVn := (NodalTraceChartComparison.normalizedLine_iff (D'.data.chart V)).mp
    (NodalTraceChartComparison.isNormalized_normalizedLine (D'.data.normalizedChart V))
  have hbV := (NodalTraceDescent.lineBaseChangeOnChart_iff D D' sq b V outer).mp hbV0 hcell
  rw [NodalTraceDescent.lineOnCompositeChart_def] at hbV
  have hEq :
      ((dmEtaleDerivedTriangleComparison k V.toCurve (V.toCurve.vcomp k) (Iso.refl _)
          hY hX (DM[V.curve])).inv.app ((Shift[X]).obj D.data.line) ≫
        L(E[V.toCurve,hY,DM[V.curve]]).map (shiftedLinePullback E[k,hX,hY] D.data.line
          D'.data.line b.hom) ≫ (D'.data.chart V).shifted.hom) ≫
      nativeEtaleSingleComparison V.curve (-1) ωs[V.family] =
      (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
        V.toCurve.vcomp k, V.family, V.prestable, outer⟩).shifted.hom ≫
        nativeEtaleSingleComparison V.curve (-1) ωs[V.family] := by
    simp only [Category.assoc]
    rw [hVn.2, hUn.2]
    exact shiftedLinePullback_paste_aux k V.toCurve hX hY (DM[V.curve]) b.hom
      (D'.data.chart V).line.hom
      (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
        V.toCurve.vcomp k, V.family, V.prestable, outer⟩).line.hom hbV
  exact (@IsIso.mono_of_iso _ _ _ _ _ hUn.1).right_cancellation _ _ hEq

/-- Given the shifted-line pasting equation on a pasted outer chart, the derived trace
base-change comparison pulls back along the chart base map to intertwine the chart image
comparisons via the derived triangle comparison. -/
private theorem nodalSquareImageOnChart_image_aux (tr : SchemeNodalTraceFamily.{u})
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (b : (P(E[k,hX,hY])).obj D.data.line ≅ D'.data.line)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a])
    (hcell : cartesianSquareCell outer = (@asIso _ _ _ _ (Bicategory.rightAdjointSquare.hcomp
        (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)))
    (hc : (dmEtaleDerivedTriangleComparison k V.toCurve (V.toCurve.vcomp k) (Iso.refl _)
          hY hX (DM[V.curve])).inv.app ((Shift[X]).obj D.data.line) ≫
        L(E[V.toCurve,hY,DM[V.curve]]).map (shiftedLinePullback E[k,hX,hY] D.data.line
          D'.data.line b.hom) ≫ (D'.data.chart V).shifted.hom =
        (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
          V.toCurve.vcomp k, V.family, V.prestable, outer⟩).shifted.hom) :
    (dmEtaleDerivedTriangleComparison a V.toBase (V.toBase.vcomp a) (Iso.refl _)
        hT hS (DM[V.base])).inv.app (nodalLineImage f hX hS D.data.line) ≫
      (L(E[V.toBase,hT,DM[V.base]])).map
        (nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
          sq D.data.line D'.data.line b.hom) ≫
      (D'.data.chart V).image.hom =
        (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
          V.toCurve.vcomp k, V.family, V.prestable, outer⟩).image.hom := by
  let U : NodalSchemeChart f :=
    ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
      V.toCurve.vcomp k, V.family, V.prestable, outer⟩
  have : PrestableFamily V.family := V.prestable
  have hUimg := NodalTraceChartComparison.isNormalized_normalizedImage (D.data.normalizedChart U)
  have hVimg := NodalTraceChartComparison.isNormalized_normalizedImage (D'.data.normalizedChart V)
  have hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.refl _) f ≪≫
      cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator V.toCurve k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) V.toCurve
          (cartesianSquareCell sq) ≪≫
        (Pseudofunctor.StrongTrans.associator V.toCurve p a).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell V.cartesian) a ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap V.family) V.toBase a) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap V.family)
          (Iso.refl _) := by
    rw [hcell, rightAdjointSquare_hcomp_iso_paste (cartesianSquareCell sq)
        (cartesianSquareCell V.cartesian)
        (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
          (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)]
    have hwR : ∀ {a b c : SchPseudofunctor.{u}} (g : a ⟶ b) (h : b ⟶ c),
        Bicategory.whiskerRightIso (Iso.refl g) h = Iso.refl (g ≫ h) := fun _ _ => by
      apply Iso.ext
      simp
    have hwL : ∀ {a b c : SchPseudofunctor.{u}} (g : a ⟶ b) (h : b ⟶ c),
        Bicategory.whiskerLeftIso g (Iso.refl h) = Iso.refl (g ≫ h) := fun _ _ => by
      apply Iso.ext
      simp
    rw [hwR, hwL, Iso.refl_trans, Iso.trans_refl]
    rfl
  have hpaste := nodalCartesianCoefficientComparison_paste sq V.cartesian outer
      (Iso.refl _) (Iso.refl _) hcoh hX hS hY hT (DM[V.curve]) (DM[V.base])
      (shiftedLinePullback E[k,hX,hY] D.data.line D'.data.line b.hom)
      (D'.data.chart V).shifted.hom (D.data.chart U).shifted.hom hc
  have hVeq : (D'.data.chart V).image.hom ≫
      (nativeEtaleDerivedPushforwardComparison V.family).app As[V.curve, V.family] =
      nodalCartesianDerivedComparison V.cartesian hY hT (DM[V.curve]) (DM[V.base])
          ((Shift[Y]).obj D'.data.line) ≫
        (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
          (D'.data.chart V).shifted.hom :=
    NodalTraceChartComparison.normalizedImage_image_comp_eq hVimg
  have hUeq : (D.data.chart U).image.hom ≫
      (nativeEtaleDerivedPushforwardComparison V.family).app As[V.curve, V.family] =
      nodalCartesianDerivedComparison outer hX hS (DM[V.curve]) (DM[V.base])
          ((Shift[X]).obj D.data.line) ≫
        (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
          (D.data.chart U).shifted.hom :=
    NodalTraceChartComparison.normalizedImage_image_comp_eq hUimg
  rw [← hVeq, ← hUeq] at hpaste
  have hPushIso := NodalTraceChartComparison.normalizedImage_isIso_pushforwardComparison hVimg
  rw [nodalCartesianTraceBaseChange_def]
  have hpaste' :
      ((dmEtaleDerivedTriangleComparison a V.toBase (V.toBase.vcomp a) (Iso.refl _)
          hT hS (DM[V.base])).inv.app (nodalLineImage f hX hS D.data.line) ≫
        (L(E[V.toBase,hT,DM[V.base]])).map
          (nodalCartesianDerivedComparison sq hX hS hY hT ((Shift[X]).obj D.data.line) ≫
            (R(E[p,hT,hY])).map (shiftedLinePullback E[k,hX,hY] D.data.line D'.data.line b.hom)) ≫
        (D'.data.chart V).image.hom) ≫
      (nativeEtaleDerivedPushforwardComparison V.family).app As[V.curve, V.family] =
      (D.data.chart U).image.hom ≫
        (nativeEtaleDerivedPushforwardComparison V.family).app As[V.curve, V.family] := by
    rw [Category.assoc, Category.assoc]
    exact hpaste
  exact (@IsIso.mono_of_iso _ _ _ _ _ hPushIso).right_cancellation _ _ hpaste'

/-- Consider a Cartesian square between morphisms of Deligne–Mumford stacks admitting affine nodal scheme charts with nodal trace descents for the same normalized scheme trace family. For a line comparison agreeing with the chart identifications on pasted squares, the induced derived comparison becomes invertible and intertwines the traces with the unit comparison after derived pullback to the base of each target chart. -/
theorem nodalSquareImageOnChart (tr : SchemeNodalTraceFamily.{u})
    (htr : IsNormalizedSchemeTraceFamily tr)
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
    (b : (P(E[k,hX,hY])).obj D.data.line ≅ D'.data.line)
    (hb : ∀ (V : NodalSchemeChart p)
        (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
          V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]),
        D.lineBaseChangeOnChart D' sq b V outer)
    (V : NodalSchemeChart p) :
    let F := L(E[V.toBase,hT,DM[V.base]])
    let μ := nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
        sq D.data.line D'.data.line b.hom
    IsIso (F.map μ) ∧ F.map (μ ≫ D'.data.trace) =
      F.map ((L(E[a,hS,hT])).map D.data.trace ≫ etaleStructureSheafPullback a hS hT) := by
  have _ := htr
  have _ := hf
  have _ := hp
  obtain ⟨outer, hcell⟩ := nodalPastedOuterSquare sq V
  have : PrestableFamily V.family := V.prestable
  have hc := nodalSquareImageOnChart_shifted_aux tr sq hX hS hY hT D D' b V outer hcell
    (hb V outer)
  have himage' := nodalSquareImageOnChart_image_aux tr sq hX hS hY hT D D' b V outer hcell hc
  have hUt := NodalTraceChartComparison.isNormalized_transportsTrace_eq
    (D.data.normalizedChart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve,
      V.toBase.vcomp a, V.toCurve.vcomp k, V.family, V.prestable, outer⟩)
  dsimp only at hUt
  rw [← NodalTraceData.trace_eq] at hUt
  have hVt := NodalTraceChartComparison.isNormalized_transportsTrace_eq (D'.data.normalizedChart V)
  rw [← NodalTraceData.trace_eq] at hVt
  have het : (⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve,
      V.toBase.vcomp a, V.toCurve.vcomp k, V.family, V.prestable, outer⟩ :
      NodalSchemeChart f).etaleTrace tr = V.etaleTrace tr := by
    rw [NodalSchemeChart.etaleTrace_def, NodalSchemeChart.etaleTrace_def]
  have h4 : (L(E[V.toBase,hT,DM[V.base]])).map
        (nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
          sq D.data.line D'.data.line b.hom) =
      (dmEtaleDerivedTriangleComparison a V.toBase (V.toBase.vcomp a) (Iso.refl _)
        hT hS (DM[V.base])).hom.app (nodalLineImage f hX hS D.data.line) ≫
        (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
          V.toCurve.vcomp k, V.family, V.prestable, outer⟩).image.hom ≫
        (D'.data.chart V).image.inv := by
    have h3 : (L(E[V.toBase,hT,DM[V.base]])).map
          (nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
            sq D.data.line D'.data.line b.hom) ≫ (D'.data.chart V).image.hom =
        (dmEtaleDerivedTriangleComparison a V.toBase (V.toBase.vcomp a) (Iso.refl _)
          hT hS (DM[V.base])).hom.app (nodalLineImage f hX hS D.data.line) ≫
          (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
            V.toCurve.vcomp k, V.family, V.prestable, outer⟩).image.hom := by
      have h := congrArg (fun s =>
        (dmEtaleDerivedTriangleComparison a V.toBase (V.toBase.vcomp a) (Iso.refl _)
          hT hS (DM[V.base])).hom.app (nodalLineImage f hX hS D.data.line) ≫ s) himage'
      simpa only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] using h
    have h5 := congrArg (fun s => s ≫ (D'.data.chart V).image.inv) h3
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h5
  constructor
  · show IsIso ((L(E[V.toBase,hT,DM[V.base]])).map
        (nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
          sq D.data.line D'.data.line b.hom))
    rw [h4]
    infer_instance
  · show (L(E[V.toBase,hT,DM[V.base]])).map
        (nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
            sq D.data.line D'.data.line b.hom ≫ D'.data.trace) =
      (L(E[V.toBase,hT,DM[V.base]])).map
        ((L(E[a,hS,hT])).map D.data.trace ≫ etaleStructureSheafPullback a hS hT)
    let α := dmEtaleDerivedTriangleComparison a V.toBase (V.toBase.vcomp a)
      (Iso.refl _) hT hS (DM[V.base])
    have hL : α.inv.app (nodalLineImage f hX hS D.data.line) ≫
        ((L(E[V.toBase,hT,DM[V.base]])).map
          (nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
            sq D.data.line D'.data.line b.hom ≫ D'.data.trace) ≫
        etaleStructureSheafPullback V.toBase hT (DM[V.base])) =
        (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
          V.toCurve.vcomp k, V.family, V.prestable, outer⟩).image.hom ≫ V.etaleTrace tr := by
      simp only [Functor.map_comp, Category.assoc]
      rw [hVt]
      exact (reassoc_of% himage') (V.etaleTrace tr)
    have hR : α.inv.app (nodalLineImage f hX hS D.data.line) ≫
        ((L(E[V.toBase,hT,DM[V.base]])).map
          ((L(E[a,hS,hT])).map D.data.trace ≫ etaleStructureSheafPullback a hS hT) ≫
        etaleStructureSheafPullback V.toBase hT (DM[V.base])) =
        (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a,
          V.toCurve.vcomp k, V.family, V.prestable, outer⟩).image.hom ≫ V.etaleTrace tr := by
      have hnat : (L(E[V.toBase.vcomp a, hS, DM[V.base]])).map D.data.trace ≫
          α.inv.app Unit[S] =
          α.inv.app (nodalLineImage f hX hS D.data.line) ≫
            (L(E[V.toBase,hT,DM[V.base]])).map ((L(E[a,hS,hT])).map D.data.trace) :=
        α.inv.naturality D.data.trace
      have hsp : α.hom.app Unit[S] ≫
          etaleStructureSheafPullback (V.toBase.vcomp a) hS (DM[V.base]) =
          (L(E[V.toBase,hT,DM[V.base]])).map (etaleStructureSheafPullback a hS hT) ≫
            etaleStructureSheafPullback V.toBase hT (DM[V.base]) :=
        etaleStructureSheafPullback_paste a V.toBase (V.toBase.vcomp a) (Iso.refl _)
          hT hS (DM[V.base])
      simp only [Functor.map_comp, Category.assoc]
      rw [← hsp, ← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id_app_assoc, hUt, het]
    have h1 := congrArg (α.hom.app (nodalLineImage f hX hS D.data.line) ≫ ·) (hL.trans hR.symm)
    simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] at h1
    exact (@IsIso.mono_of_iso _ _ _ _ _
      (etaleStructureSheafPullback_isIso V.toBase hT (DM[V.base]))).right_cancellation _ _ h1

end HodgeAtoms
