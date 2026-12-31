module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.GeometricPoints
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api.markedMapPull_isPullback_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.sliceExtension_mk_pull_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.spaceRep_point_family
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.two_fibre_comparison

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

/-- The component at `x` of an isomorphism of functors into a universe-lifted category,
lowered to the unlifted category. -/
abbrev alphaDownComp {A B : Type*} [Category A] [Category B]
    {F G : A ⥤ ULiftHom B} (αa : F ≅ G) (x : A) :
    ULiftHom.objDown (F.obj x) ≅ ULiftHom.objDown (G.obj x) :=
  ULiftHom.down.mapIso (αa.app x)

/-- The object of the stable-map stack at the identity of a chart base, defining the
chart point whose stable-map family is the tautological curve over the chart. -/
abbrev tautCurveChartPt (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op U.base⟩ :=
  ((U.toBase.app ⟨op U.base⟩).toFunctor).obj (ULift.up (Discrete.mk (𝟙 U.base)))

/-- The structure map to `Spec ℂ` of the chart point. -/
abbrev tautCurveChartG (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    U.base ⟶ Spec (.of ℂ) :=
  HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
    (tautCurveChartPt Y n β p q U)

/-- The stable-map family over `Spec ℂ` extracted from the chart point. -/
abbrev tautCurveChartXi (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    (degreeStableMapProperty Y n β).fullsubcategory.obj
      ⟨op (Over.mk (tautCurveChartG Y n β p q U))⟩ :=
  (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq
    (tautCurveChartPt Y n β p q U)).symm ▸ (tautCurveChartPt Y n β p q U).1.fiber

/-- The pullback of the chart stable-map family along a map `u : b ⟶ U.base`. -/
abbrev tautCurveΞ (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (b : Scheme.{0}) (u : b ⟶ U.base) :
    (degreeStableMapProperty Y n β).fullsubcategory.obj
      ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩ :=
  (((degreeStableMapProperty Y n β).fullsubcategory.map
    (Over.homMk u rfl).op.toLoc).toFunctor).obj (tautCurveChartXi Y n β p q U)

/-- The projection from the pulled-back chart family curve to the chart family curve. -/
abbrev tautCurveR (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (b : Scheme.{0}) (u : b ⟶ U.base) :
    (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.total ⟶
      (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total :=
  pullback.fst (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase u

/-- The pulled-back chart family curve square is cartesian. -/
theorem tautCurveHrOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (b : Scheme.{0}) (u : b ⟶ U.base) :
    IsPullback (tautCurveR Y n β p q U b u)
      (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.toBase
      (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase u :=
  IsPullback.of_hasPullback _ _

/-- The unpacked data of a full absolute target lift for a comparison square together
with a nodal scheme chart for its first projection: the slice inclusions and fibrewise
equivalence from the lift, their slice-inclusion properties, the projection comparison,
and the section assignment of the tautological curve. -/
structure TautCurveData (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) where
  iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
    (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
      (stableMapDMRealization Y n β).X.toSchPseudofunctor
  iU : (tautologicalCurve Y n β).1 ⟶
    (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
      (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1)
  eAbs : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1 ⟶
      (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1}
  iM2 : (degreeStableMapProperty Y n β).fullsubcategory ⟶
    (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
      (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (degreeStableMapProperty Y n β).fullsubcategory)
  hiMprop : IsSliceInclusion.{1, 0, 0, 1}
      (degreeStableMapProperty Y n β).fullsubcategory iM2
  hiMheq : HEq iM iM2
  hiUprop : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU
  heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence
  α : ∀ a : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ,
      (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app a ≅
      (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app a)
  hα : ∀ {a b : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : a ⟶ b),
      (tautologicalCurve Y n β).1.map f ◁ (α b).hom ≫
        ((((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).naturality f).hom) =
      ((iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).naturality f).hom ≫
        (α a).hom ▷ ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          ((stableMapDMRealization Y n β).X.toSchPseudofunctor.comp catULift.{1})).map f
  sec : ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
    T.left ⟶ x.fst.obj.of.obj.curve.total
  hsecBase : ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
    sec T x ≫ x.fst.obj.of.obj.curve.toBase = 𝟙 T.left
  hsecHom : ∀ (T : Over (Spec (.of ℂ))) (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩)
      (φ : x ⟶ y), sec T x ≫ φ.fst.down.hom.iso.hom.hom.curve.hom = sec T y
  hsecMap : ∀ {T T' : Over (Spec (.of ℂ))} (f : T' ⟶ T)
      (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
    sec T' (((tautologicalCurve Y n β).1.map f.op.toLoc).toFunctor.obj x) ≫
        pullback.fst x.fst.obj.of.obj.curve.toBase f.left =
      f.left ≫ sec T x
  hsecHomEq : ∀ (T : Over (Spec (.of ℂ)))
      (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ ψ : x ⟶ y),
      φ.fst = ψ.fst → φ = ψ
  hsecExistsHom : ∀ (T : Over (Spec (.of ℂ)))
      (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ : x.fst ⟶ y.fst),
      sec T x ≫ φ.down.hom.iso.hom.hom.curve.hom = sec T y → ∃ ψ : x ⟶ y, ψ.fst = φ
  hsecObj : ∀ (T : Over (Spec (.of ℂ)))
      (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩)
      (z : T.left ⟶ ξ.obj.of.obj.curve.total),
      z ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left →
      ∃ (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (e : x.fst ≅ ξ),
        sec T x ≫ e.hom.down.hom.iso.hom.hom.curve.hom = z

/-- A full absolute target lift for a comparison square with a nodal scheme chart
provides (nonempty) unpacked tautological-curve data for the chart. -/
theorem tautCurveData_nonempty (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hFull : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    Nonempty (TautCurveData Y n β p q U) := by
  letI := degreeStableMapProperty_isClosed Y n β
  obtain ⟨iM, iU, eAbs, hiMex, hiUex, heAbs, α, hα⟩ :=
    isUniversalStableMapTargetAbsoluteLift_unpack Y n β p q h F hFull
  obtain ⟨iM2, hiMprop, hiMheq⟩ := hiMex
  obtain ⟨sec, hsecBase, hsecHom, hsecMap, hsecHomEq, hsecExistsHom, hsecObj, hsecMark⟩ :=
    exists_tautologicalCurve_section Y n β
  exact ⟨TautCurveData.mk iM iU eAbs iM2 hiMprop hiMheq hiUex heAbs α hα sec hsecBase
    hsecHom hsecMap hsecHomEq hsecExistsHom hsecObj⟩

/-- The functor equality in the slice-inclusion property of `iM'`. -/
theorem TautCurveData.hiMfun (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) : ∀ U' : Over (Spec (.of ℂ)),
    (D.iM2.app ⟨op U'⟩).toFunctor =
      inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) U'.left U'.hom :=
  D.hiMprop.choose

/-- The functor equality in the slice-inclusion property of `iU`. -/
theorem TautCurveData.hiUfun (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) : ∀ U' : Over (Spec (.of ℂ)),
    (D.iU.app ⟨op U'⟩).toFunctor =
      inclFibre (F := (tautologicalCurve Y n β).1) U'.left U'.hom :=
  D.hiUprop.choose

/-- The section of the pulled-back chart family determined by a map `φ` into the chart
family curve over `u`. -/
abbrev TautCurveData.zOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) :=
  fun (b : Scheme.{0}) (u : b ⟶ U.base)
      (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
      (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) =>
    (tautCurveHrOf Y n β p q U b u).lift φ (𝟙 b) (Eq.trans hφ (Category.id_comp u).symm)

/-- The section `zOf` projects to `φ` in the chart family curve. -/
theorem TautCurveData.hzOf_fst (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) :
    D.zOf Y n β p q U b u φ hφ ≫ tautCurveR Y n β p q U b u = φ :=
  (tautCurveHrOf Y n β p q U b u).lift_fst _ _ _

/-- The section `zOf` is a section of the pulled-back chart family. -/
theorem TautCurveData.hzOf_base (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) :
    D.zOf Y n β p q U b u φ hφ ≫
        (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.toBase = 𝟙 b :=
  (tautCurveHrOf Y n β p q U b u).lift_snd _ _ _

/-- The tautological-curve object over `u ≫ gU` whose section is `zOf φ`. -/
abbrev TautCurveData.xOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) :=
  Classical.choose (D.hsecObj (Over.mk (u ≫ tautCurveChartG Y n β p q U))
    (ULiftHom.objUp.{1, 1} (tautCurveΞ Y n β p q U b u)) (D.zOf Y n β p q U b u φ hφ)
    (D.hzOf_base Y n β p q U b u φ hφ))

/-- The isomorphism of the stable-map part of `xOf φ` with the pulled-back chart family. -/
abbrev TautCurveData.eOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) :=
  Classical.choose (Classical.choose_spec (D.hsecObj
    (Over.mk (u ≫ tautCurveChartG Y n β p q U))
    (ULiftHom.objUp.{1, 1} (tautCurveΞ Y n β p q U b u)) (D.zOf Y n β p q U b u φ hφ)
    (D.hzOf_base Y n β p q U b u φ hφ)))

/-- The section of `xOf φ` transported along `eOf φ` is `zOf φ`. -/
theorem TautCurveData.hxOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) :
    D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) (D.xOf Y n β p q U b u φ hφ) ≫
        (D.eOf Y n β p q U b u φ hφ).hom.down.hom.iso.hom.hom.curve.hom =
      D.zOf Y n β p q U b u φ hφ :=
  Classical.choose_spec (Classical.choose_spec (D.hsecObj
    (Over.mk (u ≫ tautCurveChartG Y n β p q U))
    (ULiftHom.objUp.{1, 1} (tautCurveΞ Y n β p q U b u)) (D.zOf Y n β p q U b u φ hφ)
    (D.hzOf_base Y n β p q U b u φ hφ)))

/-- The point of the 2-fibre product over `b` determined by a map into the chart curve. -/
abbrev TautCurveData.wOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) :
    ((twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op b⟩) :=
  ((D.eAbs.app ⟨op b⟩).toFunctor).obj
    (((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
      (D.xOf Y n β p q U b u φ hφ))

/-- The lowered projection comparison at `xOf φ`. -/
abbrev TautCurveData.alphaDownOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) :
    (((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.obj
        (D.wOf Y n β p q U b u φ hφ)) ≅
      (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (D.xOf Y n β p q U b u φ hφ).fst) :=
  alphaDownComp
    (F := ((D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
      (D.eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app
        ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor)
    (G := (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} D.iM).app
        ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor)
    (B := ↑((stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op b⟩))
    (Cat.Hom.toNatIso (D.α ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩))
    (D.xOf Y n β p q U b u φ hφ)

/-- The isomorphism `eOf φ` lowered to the unlifted degree category. -/
abbrev TautCurveData.eOfDown (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) :
    @Iso.{0, 1} (↑((degreeStableMapProperty Y n β).fullsubcategory.obj
      ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) _
      ((D.xOf Y n β p q U b u φ hφ).fst :
        ↑((degreeStableMapProperty Y n β).fullsubcategory.obj
          ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩))
      (tautCurveΞ Y n β p q U b u) :=
  ⟨(D.eOf Y n β p q U b u φ hφ).hom.down, (D.eOf Y n β p q U b u φ hφ).inv.down,
   congrArg ULift.down (D.eOf Y n β p q U b u φ hφ).hom_inv_id,
   congrArg ULift.down (D.eOf Y n β p q U b u φ hφ).inv_hom_id⟩

/-- The slice inclusion `iM` sends the chart stable-map family to the chart point. -/
theorem TautCurveData.iM_chartXi (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) :
    (D.iM.app ⟨op (Over.mk (tautCurveChartG Y n β p q U))⟩).toFunctor.obj
      (tautCurveChartXi Y n β p q U) = tautCurveChartPt Y n β p q U := by
  rw [show (D.iM.app ⟨op (Over.mk (tautCurveChartG Y n β p q U))⟩).toFunctor =
      (D.iM2.app ⟨op (Over.mk (tautCurveChartG Y n β p q U))⟩).toFunctor from by
      rw [eq_of_heq D.hiMheq]]
  have h1 : (D.iM2.app ⟨op (Over.mk (tautCurveChartG Y n β p q U))⟩).toFunctor.obj
      (tautCurveChartXi Y n β p q U) =
      HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk
        (tautCurveChartG Y n β p q U) (tautCurveChartXi Y n β p q U) := by
    rw [D.hiMfun Y n β p q U (Over.mk (tautCurveChartG Y n β p q U))]
    rfl
  rw [h1]
  exact HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk_eta
    (tautCurveChartPt Y n β p q U)

/-- The comparison of the slice-included chart family pulled along `u` with the chart
point along `u`. -/
def TautCurveData.iMIso (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base) :
    (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (tautCurveΞ Y n β p q U b u)) ≅
      ((U.toBase.app ⟨op b⟩).toFunctor).obj (ULift.up (Discrete.mk u)) := by
  let a : Over.mk (u ≫ tautCurveChartG Y n β p q U) ⟶
      Over.mk (tautCurveChartG Y n β p q U) := Over.homMk u rfl
  have h0 := D.iM_chartXi Y n β p q U
  have h := (Cat.Hom.toNatIso (D.iM.naturality a.op.toLoc)).app
      (tautCurveChartXi Y n β p q U)
  exact h ≪≫
    (((stableMapDMRealization Y n β).X.toSchPseudofunctor.map u.op.toLoc).toFunctor.mapIso
      (eqToIso h0)) ≪≫
    ((Cat.Hom.toNatIso (U.toBase.naturality u.op.toLoc)).app
      (ULift.up (Discrete.mk (𝟙 U.base)))).symm

/-- Component form of the comparison isomorphism `iMIso`. -/
theorem TautCurveData.iMIso_hom (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base) :
    (D.iMIso Y n β p q U b u).hom =
      ((Cat.Hom.toNatIso (D.iM.naturality
        (Over.homMk u rfl : Over.mk (u ≫ tautCurveChartG Y n β p q U) ⟶
          Over.mk (tautCurveChartG Y n β p q U)).op.toLoc)).app
        (tautCurveChartXi Y n β p q U)).hom ≫
      (((stableMapDMRealization Y n β).X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map
        (eqToHom (D.iM_chartXi Y n β p q U))) ≫
      ((Cat.Hom.toNatIso (U.toBase.naturality u.op.toLoc)).app
        (ULift.up (Discrete.mk (𝟙 U.base)))).inv := by
  simp only [TautCurveData.iMIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    eqToIso.hom, eqToHom_map, Category.assoc]
  rfl

/-- The point of the 2-fibre product of the first projection with the chart base point
determined by a map into the chart family curve, over the base map `u`. -/
abbrev TautCurveData.phiObjOf (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) :
    CategoricalPullback ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor
      ((U.toBase.app ⟨op b⟩).toFunctor) :=
  ⟨D.wOf Y n β p q U b u φ hφ, ULift.up (Discrete.mk u),
    D.alphaDownOf Y n β p q U b u φ hφ ≪≫
      ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).mapIso
        (D.eOfDown Y n β p q U b u φ hφ) ≪≫
      D.iMIso Y n β p q U b u⟩

/-- The slice inclusion `iM` agrees with the fibre inclusion on objects. -/
theorem TautCurveData.hiMobj (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (T : Over (Spec (.of ℂ)))
    (x : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op T⟩) :
    ((D.iM.app ⟨op T⟩).toFunctor).obj x =
      (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T.left T.hom).obj x := by
  rw [show (D.iM.app ⟨op T⟩).toFunctor = (D.iM2.app ⟨op T⟩).toFunctor from by
      rw [eq_of_heq D.hiMheq], D.hiMfun Y n β p q U T]

/-- The slice inclusion `iU` agrees with the fibre inclusion on objects. -/
theorem TautCurveData.hiUobj (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (T : Over (Spec (.of ℂ)))
    (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) :
    ((D.iU.app ⟨op T⟩).toFunctor).obj x =
      (inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x := by
  rw [D.hiUfun Y n β p q U T]

/-- `phiObjOf` depends only on `φ` and the equality of its base map with `u`, not on the
chosen proof of that equality or on the name of `u`. -/
theorem TautCurveData.phiObjOf_congr (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) {u v : b ⟶ U.base}
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hu : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u)
    (hv : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = v)
    (h : u = v) :
    D.phiObjOf Y n β p q U b u φ hu = D.phiObjOf Y n β p q U b v φ hv := by
  subst h
  rfl

/-- The naturality isomorphism of the chart base point along `u`. -/
def TautCurveData.natIsoU (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base) :
    (((stableMapDMRealization Y n β).X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
        (tautCurveChartPt Y n β p q U)) ≅
      ((U.toBase.app ⟨op b⟩).toFunctor).obj (ULift.up (Discrete.mk u)) :=
  ⟨(U.toBase.naturality u.op.toLoc).inv.toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 U.base))),
   (U.toBase.naturality u.op.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 U.base))),
   congrArg (fun f => f.toNatTrans.app (ULift.up (Discrete.mk (𝟙 U.base))))
      (U.toBase.naturality u.op.toLoc).inv_hom_id,
   congrArg (fun f => f.toNatTrans.app (ULift.up (Discrete.mk (𝟙 U.base))))
      (U.toBase.naturality u.op.toLoc).hom_inv_id⟩

/-- Pulling back along `u` agrees with restricting the chart point along `u`. -/
theorem tautCurvePullChartPt (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (b : Scheme.{0}) (u : b ⟶ U.base) :
    (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.pull
        (F := (degreeStableMapProperty Y n β).fullsubcategory) u).obj
        (tautCurveChartPt Y n β p q U) =
      ((stableMapDMRealization Y n β).X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
        (tautCurveChartPt Y n β p q U) :=
  rfl

end HodgeAtoms.Stack



