module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalChartRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineImage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.chart_projections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex.of_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

/-- Pasting and naturality of the scheme-apex étale base-change comparison along a nodal chart
refinement `r : NodalChartRefinement U V`, applied to a morphism `s` out of the shifted line. -/
theorem nodalRefinement_comparison_paste
    {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (line : Mod[X])
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V)
    {B : DerivedCategory.{u + 1} (Mod[schemeStack U.curve])}
    (s : (L(E[U.toCurve, hX, DM[U.curve]])).obj ((Shift[X]).obj line) ⟶ B) :
    (dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap r.baseMap) V.toBase
        r.baseCell (DM[U.base]) hS (DM[V.base])).inv.app (nodalLineImage f hX hS line) ≫
      (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map
        (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
          ((Shift[X]).obj line) ≫
          (R(E[schemeStackMap U.family, DM[U.base], DM[U.curve]])).map s) ≫
      etaleDerivedBaseChangeSchemeApex U.family r.baseMap V.family r.curveMap r.cartesian
        (schemeTwoFibreProduct_isDeligneMumford U.family r.baseMap) B =
    nodalCartesianDerivedComparison V.cartesian hX hS (DM[V.curve]) (DM[V.base])
        ((Shift[X]).obj line) ≫
      (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
        ((dmEtaleDerivedTriangleComparison U.toCurve (schemeStackMap r.curveMap) V.toCurve
            r.curveCell (DM[U.curve]) hX (DM[V.curve])).inv.app ((Shift[X]).obj line) ≫
          (L(E[schemeStackMap r.curveMap, DM[U.curve], DM[V.curve]])).map s) := by
  let K := nodalLineImage f hX hS line
  let g := r.baseMap
  let k := r.curveMap
  let p := U.family
  let q := V.family
  let gE := E[schemeStackMap g, DM[U.base], DM[V.base]]
  let kE := E[schemeStackMap k, DM[U.curve], DM[V.curve]]
  let pE := E[schemeStackMap p, DM[U.base], DM[U.curve]]
  let qE := E[schemeStackMap q, DM[V.base], DM[V.curve]]
  let triB := dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap g) V.toBase
    r.baseCell (DM[U.base]) hS (DM[V.base])
  let triC := dmEtaleDerivedTriangleComparison U.toCurve (schemeStackMap k) V.toCurve
    r.curveCell (DM[U.curve]) hX (DM[V.curve])
  obtain ⟨Q, ha, hf, hs⟩ := schemePullbackIsTwoCartesian r.cartesian
  let sq₂ : Square[(schemeStack V.curve).toSchPseudofunctor;
      schemeStackMap k, schemeStackMap q; schemeStackMap p, schemeStackMap g] :=
    TwoCartesianSquareAt.mk Q ha hf hs
  have hcell₂ : cartesianSquareCell sq₂ = schemeNodalSquareCell r.cartesian := by
    apply Iso.ext
    ext i x
    exact Discrete.hom_eq
  obtain ⟨-, -, -, -, -, -, -, hCompEq⟩ :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  have hcE_eq : etaleDerivedBaseChangeSchemeApex p g q k r.cartesian
        (schemeTwoFibreProduct_isDeligneMumford p g) B =
      nodalCartesianDerivedComparison sq₂ (DM[U.curve]) (DM[U.base]) (DM[V.curve]) (DM[V.base]) B := by
    rw [etaleDerivedBaseChangeSchemeApex_eq_ofCell p g q k r.cartesian
      (schemeTwoFibreProduct_isDeligneMumford p g) B,
      nodalCartesianDerivedComparison_def sq₂ (DM[U.curve]) (DM[U.base]) (DM[V.curve]) (DM[V.base]) B,
      hcell₂,
      ← hCompEq (DM[U.base]) (DM[V.base]) (DM[V.curve]) (schemeStackMap g) (schemeStackMap q),
      ← hCompEq (DM[U.base]) (DM[U.curve]) (DM[V.curve]) (schemeStackMap p) (schemeStackMap k)]
  have hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) r.curveCell f ≪≫
      cartesianSquareCell V.cartesian =
    (Pseudofunctor.StrongTrans.associator (schemeStackMap k) U.toCurve f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap k)
        (cartesianSquareCell U.cartesian) ≪≫
      (Pseudofunctor.StrongTrans.associator (schemeStackMap k) (schemeStackMap p)
        U.toBase).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq₂) U.toBase ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap q) (schemeStackMap g)
        U.toBase) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap q) r.baseCell := by
    apply Iso.ext
    have hr := congrArg Iso.hom r.coheres
    rw [hcell₂]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, asIso_hom, Bicategory.rightAdjointSquare.hcomp,
      Category.assoc] at hr ⊢
    exact hr
  have hpaste_raw := nodalCartesianDerivedComparison_paste U.cartesian sq₂ V.cartesian
    r.curveCell r.baseCell hcoh hX hS (DM[U.curve]) (DM[U.base]) (DM[V.curve]) (DM[V.base])
    ((Shift[X]).obj line)
  have hpaste : triB.inv.app K ≫
      (L(gE)).map (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
        ((Shift[X]).obj line)) ≫
      nodalCartesianDerivedComparison sq₂ (DM[U.curve]) (DM[U.base]) (DM[V.curve]) (DM[V.base])
        ((L(E[U.toCurve, hX, DM[U.curve]])).obj ((Shift[X]).obj line)) =
      nodalCartesianDerivedComparison V.cartesian hX hS (DM[V.curve]) (DM[V.base])
        ((Shift[X]).obj line) ≫
      (R(qE)).map (triC.inv.app ((Shift[X]).obj line)) := by
    have hstep := congrArg (· ≫ (R(qE)).map (triC.inv.app ((Shift[X]).obj line))) hpaste_raw
    have hinv : (R(qE)).map (triC.hom.app ((Shift[X]).obj line)) ≫
        (R(qE)).map (triC.inv.app ((Shift[X]).obj line)) =
        𝟙 ((R(qE)).obj ((L(kE)).obj ((L(E[U.toCurve, hX, DM[U.curve]])).obj
          ((Shift[X]).obj line)))) := by
      rw [← (R(qE)).map_comp, Iso.hom_inv_id_app]
      exact (R(qE)).map_id _
    have hL : (triB.inv.app K ≫
        (L(gE)).map (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
          ((Shift[X]).obj line)) ≫
        nodalCartesianDerivedComparison sq₂ (DM[U.curve]) (DM[U.base]) (DM[V.curve]) (DM[V.base])
          ((L(E[U.toCurve, hX, DM[U.curve]])).obj ((Shift[X]).obj line)) ≫
        (R(qE)).map (triC.hom.app ((Shift[X]).obj line))) ≫
        (R(qE)).map (triC.inv.app ((Shift[X]).obj line)) =
        triB.inv.app K ≫
        (L(gE)).map (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
          ((Shift[X]).obj line)) ≫
        nodalCartesianDerivedComparison sq₂ (DM[U.curve]) (DM[U.base]) (DM[V.curve]) (DM[V.base])
          ((L(E[U.toCurve, hX, DM[U.curve]])).obj ((Shift[X]).obj line)) := by
      rw [Category.assoc, Category.assoc, Category.assoc, hinv, Category.comp_id]
    exact hL.symm.trans hstep
  have hcE_nat : (L(gE)).map ((R(pE)).map s) ≫
      nodalCartesianDerivedComparison sq₂ (DM[U.curve]) (DM[U.base]) (DM[V.curve]) (DM[V.base]) B =
      nodalCartesianDerivedComparison sq₂ (DM[U.curve]) (DM[U.base]) (DM[V.curve]) (DM[V.base])
        ((L(E[U.toCurve, hX, DM[U.curve]])).obj ((Shift[X]).obj line)) ≫
      (R(qE)).map ((L(kE)).map s) := by
    rw [nodalCartesianDerivedComparison_def sq₂, nodalCartesianDerivedComparison_def sq₂]
    exact (dmDerivedBaseChangeComparisonOfCell (schemeStackMap p) (schemeStackMap g)
      (schemeStackMap k) (schemeStackMap q) (cartesianSquareCell sq₂)
      (DM[U.curve]) (DM[U.base]) (DM[V.curve]) (DM[V.base])
      (dmDerivedPullbackCompIso (schemeStackMap g) (schemeStackMap q) (DM[U.base]) (DM[V.base])
        (DM[V.curve]))
      (dmDerivedPullbackCompIso (schemeStackMap p) (schemeStackMap k) (DM[U.base]) (DM[U.curve])
        (DM[V.curve]))).naturality s
  show triB.inv.app K ≫
      (L(gE)).map (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
        ((Shift[X]).obj line) ≫ (R(pE)).map s) ≫
      etaleDerivedBaseChangeSchemeApex p g q k r.cartesian
        (schemeTwoFibreProduct_isDeligneMumford p g) B =
    nodalCartesianDerivedComparison V.cartesian hX hS (DM[V.curve]) (DM[V.base])
        ((Shift[X]).obj line) ≫
      (R(qE)).map (triC.inv.app ((Shift[X]).obj line) ≫ (L(kE)).map s)
  rw [hcE_eq, (L(gE)).map_comp, Category.assoc, hcE_nat, ← Category.assoc, ← Category.assoc,
    Category.assoc (triB.inv.app K), hpaste, Category.assoc, ← (R(qE)).map_comp]

/-- First half of the abstract categorical chase: assemble the pushforward naturality,
scheme mate agreement, and `U`-normalization faces. -/
theorem nodalTraceRefinement_chase_half1
    {C₁ C₂ D E : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* E]
    (L : C₁ ⥤ C₂) (R : D ⥤ C₂) (J : E ⥤ C₂)
    {a1 a2 a5 : C₁} {e1 e2 e3 : E} {b1 b2 b3 : D}
    {imgU : a1 ⟶ a2} {u : L.obj a2 ⟶ J.obj e1} {cZ : e1 ⟶ e2} {d : e2 ⟶ e3}
    {bV : J.obj e3 ⟶ R.obj b3} {aU : a2 ⟶ a5} {bU : J.obj e2 ⟶ R.obj b2}
    {cE : L.obj a5 ⟶ R.obj b1} {v : b1 ⟶ b2} {d' : b2 ⟶ b3} {mU : a1 ⟶ a5}
    (hpush : J.map d ≫ bV = bU ≫ R.map d')
    (hmate : u ≫ J.map cZ ≫ bU = L.map aU ≫ cE ≫ R.map v)
    (hnormU : imgU ≫ aU = mU) :
    (L.map imgU ≫ u ≫ J.map (cZ ≫ d)) ≫ bV = L.map mU ≫ cE ≫ R.map (v ≫ d') := by
  calc
    (L.map imgU ≫ u ≫ J.map (cZ ≫ d)) ≫ bV
      = L.map imgU ≫ u ≫ J.map cZ ≫ (J.map d ≫ bV) := by
          rw [J.map_comp]; simp only [Category.assoc]
    _ = L.map imgU ≫ (u ≫ J.map cZ ≫ bU) ≫ R.map d' := by
          rw [hpush]; simp only [Category.assoc]
    _ = L.map (imgU ≫ aU) ≫ cE ≫ R.map (v ≫ d') := by
          rw [hmate, L.map_comp, R.map_comp]; simp only [Category.assoc]
    _ = L.map mU ≫ cE ≫ R.map (v ≫ d') := by rw [hnormU]

/-- Second half of the abstract categorical chase: assemble the pasting, shifted-line
compatibility, and `V`-normalization faces. -/
theorem nodalTraceRefinement_chase_half2
    {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    (L : C₁ ⥤ C₂) (R : D ⥤ C₂)
    {a1 a5 : C₁} {a0 a6 : C₂} {b0 b1 b3 : D}
    {triB : a0 ⟶ L.obj a1} {imgV : a0 ⟶ a6} {bV : a6 ⟶ R.obj b3}
    {cE : L.obj a5 ⟶ R.obj b1} {vd' : b1 ⟶ b3}
    {mU : a1 ⟶ a5} {mV : a0 ⟶ R.obj b0} {shV : b0 ⟶ b3} {s01 : b0 ⟶ b1}
    (hpaste : triB ≫ L.map mU ≫ cE = mV ≫ R.map s01)
    (hline : s01 ≫ vd' = shV)
    (hnormV : imgV ≫ bV = mV ≫ R.map shV) :
    triB ≫ L.map mU ≫ cE ≫ R.map vd' = imgV ≫ bV := by
  calc
    triB ≫ L.map mU ≫ cE ≫ R.map vd'
      = (triB ≫ L.map mU ≫ cE) ≫ R.map vd' := by simp only [Category.assoc]
    _ = mV ≫ R.map (s01 ≫ vd') := by rw [hpaste, R.map_comp]; simp only [Category.assoc]
    _ = mV ≫ R.map shV := by rw [hline]
    _ = imgV ≫ bV := hnormV.symm

/-- Abstract categorical assembly of the refinement image equation from its six diagram faces. -/
theorem nodalTraceRefinement_image_chase
    {C₁ C₂ D E : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* E]
    (L : C₁ ⥤ C₂) (R : D ⥤ C₂) (J : E ⥤ C₂)
    {a1 a2 a5 : C₁} {a0 : C₂} {e1 e2 e3 : E}
    {b0 b1 b2 b3 : D}
    {triB : a0 ⟶ L.obj a1}
    {imgU : a1 ⟶ a2} {imgV : a0 ⟶ J.obj e3}
    {u : L.obj a2 ⟶ J.obj e1} {cZ : e1 ⟶ e2} {d : e2 ⟶ e3}
    {bV : J.obj e3 ⟶ R.obj b3} [Mono bV]
    {aU : a2 ⟶ a5} {bU : J.obj e2 ⟶ R.obj b2}
    {cE : L.obj a5 ⟶ R.obj b1}
    {v : b1 ⟶ b2} {d' : b2 ⟶ b3}
    {mU : a1 ⟶ a5} {mV : a0 ⟶ R.obj b0}
    {shV : b0 ⟶ b3} {s01 : b0 ⟶ b1}
    (hpush : J.map d ≫ bV = bU ≫ R.map d')
    (hmate : u ≫ J.map cZ ≫ bU = L.map aU ≫ cE ≫ R.map v)
    (hnormU : imgU ≫ aU = mU)
    (hpaste : triB ≫ L.map mU ≫ cE = mV ≫ R.map s01)
    (hline : s01 ≫ v ≫ d' = shV)
    (hnormV : imgV ≫ bV = mV ≫ R.map shV) :
    triB ≫ L.map imgU ≫ u ≫ J.map (cZ ≫ d) = imgV := by
  apply (cancel_mono bV).mp
  rw [Category.assoc, nodalTraceRefinement_chase_half1 L R J hpush hmate hnormU]
  exact nodalTraceRefinement_chase_half2 L R hpaste hline hnormV

/-- Unfolded form of `schemeMateAgreement` in terms of `derivedPushforwardBaseChange`,
`etaleDerivedBaseChangeSchemeApex`, and the explicit total left derived pullback functor. -/
theorem schemeMateAgreement_unfolded {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (K : DerivedCategory C.Modules) :
    (nativeEtaleDerivedPullbackComparison g).app ((Stacks.Duality.derivedPushforward f).obj K) ≫
      (J[S']).map ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app K) ≫
      (nativeEtaleDerivedPushforwardComparison f').app
        ((@Functor.totalLeftDerived _ _ _ _ _ _
          (Functor.mapHomologicalComplex (Scheme.Modules.pullback g') (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q)
          DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
          (Scheme.Modules.hasAbsoluteLeftDerivedPullback g').choose).obj K) =
    (L(E[schemeStackMap g, DM[S], DM[S']])).map ((nativeEtaleDerivedPushforwardComparison f).app K) ≫
      etaleDerivedBaseChangeSchemeApex f g f' g' sq
        (schemeTwoFibreProduct_isDeligneMumford f g) ((J[C]).obj K) ≫
      (R(E[schemeStackMap f', DM[S'], DM[C']])).map
        ((nativeEtaleDerivedPullbackComparison g').app K) := by
  have hsm := schemeMateAgreement f g f' g' sq K
  rw [schemeFlatBaseChangeLhs_eq, schemeFlatBaseChangeRhs_eq,
    schemeFlatBaseChangeCmpU_eq, schemeFlatBaseChangeCmpB_eq,
    schemeFlatBaseChangeCmpA_eq, schemeFlatBaseChangeCmpCE_eq,
    schemeFlatBaseChangeCmpV_eq] at hsm
  have hcZ : schemeFlatBaseChangeCmpC f f' g g' sq K =
      (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app K := by
    delta schemeFlatBaseChangeCmpC
    exact congrArg (fun h => (Scheme.Modules.derivedPushforwardBaseChange f f' g g' h).app K)
      (proof_irrel _ ⟨sq.w⟩)
  rw [hcZ] at hsm
  exact hsm

/-- Associativity, functoriality of `L` and `R`, and a middle equality `hmid` give the
refinement image step. -/
theorem comp_mate_step
    {C0 C2 C3 D : Type*} [Category C0] [Category C2] [Category C3] [Category D]
    (L : C0 ⥤ D) (R : C2 ⥤ D) (J : C3 ⥤ C2)
    {K W Z : C0} (img : K ⟶ W) (P : W ⟶ Z)
    {X1 X2 : D} (A : L.obj W ⟶ X1) (B : X1 ⟶ X2)
    {S0 S1 : C3} (shift : S0 ⟶ S1)
    {Qin : C2} (apex : L.obj Z ⟶ R.obj Qin) (Q : Qin ⟶ J.obj S0)
    (C1 : X2 ⟶ R.obj (J.obj S0))
    (hmid : A ≫ B ≫ C1 = L.map P ≫ apex ≫ R.map Q) :
    L.map img ≫ (A ≫ B ≫ C1) ≫ R.map (J.map shift) =
      L.map (img ≫ P) ≫ apex ≫ R.map (Q ≫ J.map shift) := by
  rw [L.map_comp, R.map_comp, hmid]
  simp only [Category.assoc]

/-- Naturality of `nativeEtaleDerivedPushforwardComparison` along the shifted-line pullback map of
a nodal chart refinement. -/
theorem nodalTraceRefinement_push_nat
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V) :
    letI : PrestableFamily U.family := U.prestable
    letI : PrestableFamily V.family := V.prestable
    (J[V.base]).map
        ((Stacks.Duality.derivedPushforward V.family).map
          (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
            U.prestable)) ≫
      (nativeEtaleDerivedPushforwardComparison V.family).app As[V.curve, V.family] =
    (nativeEtaleDerivedPushforwardComparison V.family).app
        ((@Functor.totalLeftDerived _ _ _ _ _ _
          (Functor.mapHomologicalComplex (Scheme.Modules.pullback r.curveMap) (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q)
          DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
          (Scheme.Modules.hasAbsoluteLeftDerivedPullback r.curveMap).choose).obj
          As[U.curve, U.family]) ≫
      (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
        ((J[V.curve]).map
          (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
            U.prestable)) := by
  let _ : PrestableFamily U.family := U.prestable
  let _ : PrestableFamily V.family := V.prestable
  exact (nativeEtaleDerivedPushforwardComparison V.family).naturality
    (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian U.prestable)

/-- Reassociated form of shifted-line compatibility on a nodal chart refinement. -/
theorem nodalTraceRefinement_line_eq
    {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {hX : IsDeligneMumford X}
    {hS : IsDeligneMumford S} {line : Mod[X]}
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V)
    (cU : NodalTraceChartComparison (hX := hX) (hS := hS) line U)
    (cV : NodalTraceChartComparison (hX := hX) (hS := hS) line V)
    (hcr : r.lineCompatibility cU cV) :
    letI : PrestableFamily U.family := U.prestable
    letI : PrestableFamily V.family := V.prestable
    ((dmEtaleDerivedTriangleComparison U.toCurve (schemeStackMap r.curveMap) V.toCurve
        r.curveCell (DM[U.curve]) hX (DM[V.curve])).inv.app ((Shift[X]).obj line) ≫
      (L(E[schemeStackMap r.curveMap, DM[U.curve], DM[V.curve]])).map cU.shifted.hom) ≫
      (nativeEtaleDerivedPullbackComparison r.curveMap).app As[U.curve, U.family] ≫
      (J[V.curve]).map
        (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian U.prestable) =
      cV.shifted.hom := by
  let _ : PrestableFamily U.family := U.prestable
  let _ : PrestableFamily V.family := V.prestable
  rw [Category.assoc]
  exact (NodalChartRefinement.lineCompatibility_def r cU cV).mp hcr

set_option profiler true in
/-- Step 1 of `nodalTraceRefinement_image_half1`: apply pushforward naturality. -/
theorem nodalTraceRefinement_image_half1_step1
    {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (line : Mod[X])
    (chart : ∀ U : NodalSchemeChart f, NodalTraceChartComparison (hX := hX) (hS := hS) line U)
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V) :
    letI : PrestableFamily U.family := U.prestable
    letI : PrestableFamily V.family := V.prestable
    ((L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map (chart U).image.hom ≫
      (nativeEtaleDerivedPullbackComparison r.baseMap).app
        ((Stacks.Duality.derivedPushforward U.family).obj As[U.curve, U.family]) ≫
      (J[V.base]).map
        ((Scheme.Modules.derivedPushforwardBaseChange U.family V.family r.baseMap r.curveMap
            ⟨r.cartesian.w⟩).app As[U.curve, U.family] ≫
          (Stacks.Duality.derivedPushforward V.family).map
            (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
              U.prestable))) ≫
      (nativeEtaleDerivedPushforwardComparison V.family).app As[V.curve, V.family] =
    (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map (chart U).image.hom ≫
      ((nativeEtaleDerivedPullbackComparison r.baseMap).app
          ((Stacks.Duality.derivedPushforward U.family).obj As[U.curve, U.family]) ≫
        (J[V.base]).map
          ((Scheme.Modules.derivedPushforwardBaseChange U.family V.family r.baseMap r.curveMap
              ⟨r.cartesian.w⟩).app As[U.curve, U.family]) ≫
        (nativeEtaleDerivedPushforwardComparison V.family).app
          ((@Functor.totalLeftDerived _ _ _ _ _ _
            (Functor.mapHomologicalComplex (Scheme.Modules.pullback r.curveMap) (ComplexShape.up ℤ) ⋙
              DerivedCategory.Q)
            DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
            (Scheme.Modules.hasAbsoluteLeftDerivedPullback r.curveMap).choose).obj
            As[U.curve, U.family])) ≫
      (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
        ((J[V.curve]).map
          (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
            U.prestable)) := by
  let _ : PrestableFamily U.family := U.prestable
  let _ : PrestableFamily V.family := V.prestable
  rw [(J[V.base]).map_comp]
  simp only [Category.assoc, nodalTraceRefinement_push_nat r]

set_option profiler true in
/-- Step 2 of `nodalTraceRefinement_image_half1`: apply scheme mate agreement. -/
theorem nodalTraceRefinement_image_half1_step2
    {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (line : Mod[X])
    (chart : ∀ U : NodalSchemeChart f, NodalTraceChartComparison (hX := hX) (hS := hS) line U)
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V) :
    letI : PrestableFamily U.family := U.prestable
    letI : PrestableFamily V.family := V.prestable
    (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map (chart U).image.hom ≫
      ((nativeEtaleDerivedPullbackComparison r.baseMap).app
          ((Stacks.Duality.derivedPushforward U.family).obj As[U.curve, U.family]) ≫
        (J[V.base]).map
          ((Scheme.Modules.derivedPushforwardBaseChange U.family V.family r.baseMap r.curveMap
              ⟨r.cartesian.w⟩).app As[U.curve, U.family]) ≫
        (nativeEtaleDerivedPushforwardComparison V.family).app
          ((@Functor.totalLeftDerived _ _ _ _ _ _
            (Functor.mapHomologicalComplex (Scheme.Modules.pullback r.curveMap) (ComplexShape.up ℤ) ⋙
              DerivedCategory.Q)
            DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
            (Scheme.Modules.hasAbsoluteLeftDerivedPullback r.curveMap).choose).obj
            As[U.curve, U.family])) ≫
      (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
        ((J[V.curve]).map
          (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
            U.prestable)) =
    (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map
        ((chart U).image.hom ≫
          (nativeEtaleDerivedPushforwardComparison U.family).app As[U.curve, U.family]) ≫
      etaleDerivedBaseChangeSchemeApex U.family r.baseMap V.family r.curveMap r.cartesian
        (schemeTwoFibreProduct_isDeligneMumford U.family r.baseMap)
        ((J[U.curve]).obj As[U.curve, U.family]) ≫
      (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
        ((nativeEtaleDerivedPullbackComparison r.curveMap).app As[U.curve, U.family] ≫
          (J[V.curve]).map
            (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
              U.prestable)) := by
  let _ : PrestableFamily U.family := U.prestable
  let _ : PrestableFamily V.family := V.prestable
  refine comp_mate_step (L := L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]]))
    (R := R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]]))
    (J := J[V.curve])
    (img := (chart U).image.hom)
    (P := (nativeEtaleDerivedPushforwardComparison U.family).app As[U.curve, U.family])
    (A := (nativeEtaleDerivedPullbackComparison r.baseMap).app
      ((Stacks.Duality.derivedPushforward U.family).obj As[U.curve, U.family]))
    (B := (J[V.base]).map
      ((Scheme.Modules.derivedPushforwardBaseChange U.family V.family r.baseMap r.curveMap
        ⟨r.cartesian.w⟩).app As[U.curve, U.family]))
    (C1 := (nativeEtaleDerivedPushforwardComparison V.family).app
      ((@Functor.totalLeftDerived _ _ _ _ _ _
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback r.curveMap) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
        (Scheme.Modules.hasAbsoluteLeftDerivedPullback r.curveMap).choose).obj
        As[U.curve, U.family]))
    (shift := schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
      U.prestable)
    (apex := etaleDerivedBaseChangeSchemeApex U.family r.baseMap V.family r.curveMap r.cartesian
      (schemeTwoFibreProduct_isDeligneMumford U.family r.baseMap)
      ((J[U.curve]).obj As[U.curve, U.family]))
    (Q := (nativeEtaleDerivedPullbackComparison r.curveMap).app As[U.curve, U.family])
    (hmid := schemeMateAgreement_unfolded U.family r.baseMap V.family r.curveMap r.cartesian
      As[U.curve, U.family])

set_option profiler true in
/-- Step 3 of `nodalTraceRefinement_image_half1`: apply `U`-normalization. -/
theorem nodalTraceRefinement_image_half1_step3
    {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (line : Mod[X])
    (chart : ∀ U : NodalSchemeChart f, NodalTraceChartComparison (hX := hX) (hS := hS) line U)
    (hn : ∀ U, (chart U).normalizedImage)
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V) :
    letI : PrestableFamily U.family := U.prestable
    letI : PrestableFamily V.family := V.prestable
    (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map
        ((chart U).image.hom ≫
          (nativeEtaleDerivedPushforwardComparison U.family).app As[U.curve, U.family]) ≫
      etaleDerivedBaseChangeSchemeApex U.family r.baseMap V.family r.curveMap r.cartesian
        (schemeTwoFibreProduct_isDeligneMumford U.family r.baseMap)
        ((J[U.curve]).obj As[U.curve, U.family]) ≫
      (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
        ((nativeEtaleDerivedPullbackComparison r.curveMap).app As[U.curve, U.family] ≫
          (J[V.curve]).map
            (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
              U.prestable)) =
    (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map
        (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
            ((Shift[X]).obj line) ≫
          (R(E[schemeStackMap U.family, DM[U.base], DM[U.curve]])).map (chart U).shifted.hom) ≫
      etaleDerivedBaseChangeSchemeApex U.family r.baseMap V.family r.curveMap r.cartesian
        (schemeTwoFibreProduct_isDeligneMumford U.family r.baseMap)
        ((J[U.curve]).obj As[U.curve, U.family]) ≫
      (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
        ((nativeEtaleDerivedPullbackComparison r.curveMap).app As[U.curve, U.family] ≫
          (J[V.curve]).map
            (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
              U.prestable)) := by
  let _ : PrestableFamily U.family := U.prestable
  let _ : PrestableFamily V.family := V.prestable
  rw [NodalTraceChartComparison.normalizedImage_image_comp_eq (hn U)]

set_option profiler true in
/-- First half of `nodalTraceRefinement_image_eq`: pushforward naturality, scheme mate agreement,
and `U`-normalization. -/
theorem nodalTraceRefinement_image_half1
    {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (line : Mod[X])
    (chart : ∀ U : NodalSchemeChart f, NodalTraceChartComparison (hX := hX) (hS := hS) line U)
    (hn : ∀ U, (chart U).normalizedImage)
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V) :
    letI : PrestableFamily U.family := U.prestable
    letI : PrestableFamily V.family := V.prestable
    ((L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map (chart U).image.hom ≫
      (nativeEtaleDerivedPullbackComparison r.baseMap).app
        ((Stacks.Duality.derivedPushforward U.family).obj As[U.curve, U.family]) ≫
      (J[V.base]).map
        ((Scheme.Modules.derivedPushforwardBaseChange U.family V.family r.baseMap r.curveMap
            ⟨r.cartesian.w⟩).app As[U.curve, U.family] ≫
          (Stacks.Duality.derivedPushforward V.family).map
            (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
              U.prestable))) ≫
      (nativeEtaleDerivedPushforwardComparison V.family).app As[V.curve, V.family] =
    (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map
        (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
            ((Shift[X]).obj line) ≫
          (R(E[schemeStackMap U.family, DM[U.base], DM[U.curve]])).map (chart U).shifted.hom) ≫
      etaleDerivedBaseChangeSchemeApex U.family r.baseMap V.family r.curveMap r.cartesian
        (schemeTwoFibreProduct_isDeligneMumford U.family r.baseMap)
        ((J[U.curve]).obj As[U.curve, U.family]) ≫
      (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
        ((nativeEtaleDerivedPullbackComparison r.curveMap).app As[U.curve, U.family] ≫
          (J[V.curve]).map
            (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
              U.prestable)) := by
  let _ : PrestableFamily U.family := U.prestable
  let _ : PrestableFamily V.family := V.prestable
  exact (nodalTraceRefinement_image_half1_step1 f hX hS line chart r).trans
    ((nodalTraceRefinement_image_half1_step2 f hX hS line chart r).trans
      (nodalTraceRefinement_image_half1_step3 f hX hS line chart hn r))

set_option profiler true in
/-- Second half of `nodalTraceRefinement_image_eq`: comparison pasting, shifted-line compatibility,
and `V`-normalization. -/
theorem nodalTraceRefinement_image_half2
    {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (line : Mod[X])
    (chart : ∀ U : NodalSchemeChart f, NodalTraceChartComparison (hX := hX) (hS := hS) line U)
    (hn : ∀ U, (chart U).normalizedImage)
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V)
    (hcr : r.lineCompatibility (chart U) (chart V)) :
    letI : PrestableFamily U.family := U.prestable
    letI : PrestableFamily V.family := V.prestable
    (dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap r.baseMap) V.toBase
        r.baseCell (DM[U.base]) hS (DM[V.base])).inv.app (nodalLineImage f hX hS line) ≫
      (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map
        (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
            ((Shift[X]).obj line) ≫
          (R(E[schemeStackMap U.family, DM[U.base], DM[U.curve]])).map (chart U).shifted.hom) ≫
      etaleDerivedBaseChangeSchemeApex U.family r.baseMap V.family r.curveMap r.cartesian
        (schemeTwoFibreProduct_isDeligneMumford U.family r.baseMap)
        ((J[U.curve]).obj As[U.curve, U.family]) ≫
      (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]])).map
        ((nativeEtaleDerivedPullbackComparison r.curveMap).app As[U.curve, U.family] ≫
          (J[V.curve]).map
            (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
              U.prestable)) =
    (chart V).image.hom ≫
      (nativeEtaleDerivedPushforwardComparison V.family).app As[V.curve, V.family] := by
  let _ : PrestableFamily U.family := U.prestable
  let _ : PrestableFamily V.family := V.prestable
  exact nodalTraceRefinement_chase_half2
    (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]]))
    (R(E[schemeStackMap V.family, DM[V.base], DM[V.curve]]))
    (hpaste := nodalRefinement_comparison_paste f hX hS line r (chart U).shifted.hom)
    (hline := nodalTraceRefinement_line_eq r (chart U) (chart V) hcr)
    (hnormV := NodalTraceChartComparison.normalizedImage_image_comp_eq (hn V))

set_option profiler true in
/-- For any refinement of nodal scheme charts with normalized image comparisons and shifted-line
compatibility, pulling back the image comparison on `U` along the base map and applying the
native-to-étale pullback comparison and scheme base change on the shifted dualizing line yields
the image comparison on `V`. -/
theorem nodalTraceRefinement_image_eq
    {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (line : Mod[X])
    (chart : ∀ U : NodalSchemeChart f, NodalTraceChartComparison (hX := hX) (hS := hS) line U)
    (hn : ∀ U, (chart U).normalizedImage)
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V)
    (hcr : r.lineCompatibility (chart U) (chart V)) :
    letI : PrestableFamily U.family := U.prestable
    letI : PrestableFamily V.family := V.prestable
    (dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap r.baseMap) V.toBase
        r.baseCell (DM[U.base]) hS (DM[V.base])).inv.app (nodalLineImage f hX hS line) ≫
      (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map (chart U).image.hom ≫
      (nativeEtaleDerivedPullbackComparison r.baseMap).app
        ((Stacks.Duality.derivedPushforward U.family).obj As[U.curve, U.family]) ≫
      (J[V.base]).map
        ((Scheme.Modules.derivedPushforwardBaseChange U.family V.family r.baseMap r.curveMap
            ⟨r.cartesian.w⟩).app As[U.curve, U.family] ≫
          (Stacks.Duality.derivedPushforward V.family).map
            (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian
              U.prestable)) =
      (chart V).image.hom := by
  let _ : PrestableFamily U.family := U.prestable
  let _ : PrestableFamily V.family := V.prestable
  have _ : IsIso ((nativeEtaleDerivedPushforwardComparison V.family).app As[V.curve, V.family]) :=
    NodalTraceChartComparison.normalizedImage_isIso_pushforwardComparison (hn V)
  apply (cancel_mono ((nativeEtaleDerivedPushforwardComparison V.family).app As[V.curve, V.family])).mp
  rw [Category.assoc, nodalTraceRefinement_image_half1 f hX hS line chart hn r]
  exact nodalTraceRefinement_image_half2 f hX hS line chart hn r hcr

end HodgeAtoms
