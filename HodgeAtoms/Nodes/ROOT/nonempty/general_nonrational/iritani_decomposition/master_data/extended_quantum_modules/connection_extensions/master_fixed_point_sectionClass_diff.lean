module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import Mathlib.Topology.CompactOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.borel_section_difference_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.curve_fundamental_class_h2_generates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.borel_h2_kernel_eq_fibre_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_infinity_fixed_paths
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_special_fixed_paths
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_fixed_point_classification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_outside_special_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_special_fibre_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_center_fibre_step
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_space_base_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
set_option quotPrecheck false in
local notation "Cen[" X "," I "]" => masterBlowupCentre X I
set_option quotPrecheck false in
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I
set_option quotPrecheck false in
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- Two constant section maps at fixed points joined by a path through fixed points induce
the same map on integral singular homology of the finite Borel models, in every degree and
at every stage. -/
@[blueprint "borel_section_eq_of_fixed_path"]
theorem borelSection_homology_eq_of_fixed_path
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    {w w' : Y} (hw : ∀ t : ℂˣ, t • w = w) (hw' : ∀ t : ℂˣ, t • w' = w')
    (gam : C(unitInterval, Y)) (hgam0 : gam 0 = w) (hgam1 : gam 1 = w')
    (hgamfix : ∀ (s : unitInterval) (t : ℂˣ), t • gam s = gam s)
    (k n : ℕ) (σ : ↑(AlgebraicTopology.Singular.Homology ℤ
      (borelApproximation PUnit.{1} k) n)) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map
        (borelApproximationMap (ContinuousMap.const PUnit.{1} w)
          (fun t _ => (hw t).symm) k)).hom σ =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} w')
            (fun t _ => (hw' t).symm) k)).hom σ := by
  have hcont0 : Continuous (fun p : unitInterval ×
        (Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ) × PUnit.{1}) =>
      TauCeti.BalancedProduct.mk ℂˣ p.2.1 (gam p.1)) := by
    refine continuous_quotient_mk'.comp ?_
    fun_prop
  let Hfun : unitInterval × (borelApproximation PUnit.{1} k) →
      borelApproximation Y k :=
    fun p => TauCeti.BalancedProduct.mapRight (fun _ => gam p.1)
      (fun t _ => (hgamfix p.1 t).symm) p.2
  have hHcont : Continuous Hfun := by
    apply Topology.IsQuotientMap.continuous_lift_prod_right
      (f := fun q : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ) × PUnit.{1} =>
        TauCeti.BalancedProduct.mk ℂˣ q.1 q.2) isQuotientMap_quotient_mk'
    show Continuous (fun p : unitInterval ×
        (Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ) × PUnit.{1}) =>
      TauCeti.BalancedProduct.mapRight (fun _ => gam p.1) _
        (TauCeti.BalancedProduct.mk ℂˣ p.2.1 p.2.2))
    simpa using hcont0
  have hH0 : ∀ x, Hfun (0, x) =
      (borelApproximationMap (ContinuousMap.const PUnit.{1} w)
        (fun t _ => (hw t).symm) k).hom x := by
    intro x
    induction x using TauCeti.BalancedProduct.ind with
    | h e a =>
      have h1 : Hfun (0, TauCeti.BalancedProduct.mk ℂˣ e a) =
          TauCeti.BalancedProduct.mk ℂˣ e (gam 0) :=
        TauCeti.BalancedProduct.mapRight_mk _ _ _ _
      have h2 : (borelApproximationMap (ContinuousMap.const PUnit.{1} w)
            (fun t _ => (hw t).symm) k).hom (TauCeti.BalancedProduct.mk ℂˣ e a) =
          TauCeti.BalancedProduct.mk ℂˣ e w :=
        borelApproximationMap_mk _ _ _ _ _
      rw [h1, hgam0, h2]
  have hH1 : ∀ x, Hfun (1, x) =
      (borelApproximationMap (ContinuousMap.const PUnit.{1} w')
        (fun t _ => (hw' t).symm) k).hom x := by
    intro x
    induction x using TauCeti.BalancedProduct.ind with
    | h e a =>
      have h1 : Hfun (1, TauCeti.BalancedProduct.mk ℂˣ e a) =
          TauCeti.BalancedProduct.mk ℂˣ e (gam 1) :=
        TauCeti.BalancedProduct.mapRight_mk _ _ _ _
      have h2 : (borelApproximationMap (ContinuousMap.const PUnit.{1} w')
            (fun t _ => (hw' t).symm) k).hom (TauCeti.BalancedProduct.mk ℂˣ e a) =
          TauCeti.BalancedProduct.mk ℂˣ e w' :=
        borelApproximationMap_mk _ _ _ _ _
      rw [h1, hgam1, h2]
  have hhom : ((borelApproximationMap (ContinuousMap.const PUnit.{1} w)
        (fun t _ => (hw t).symm) k).hom).Homotopic
      ((borelApproximationMap (ContinuousMap.const PUnit.{1} w')
        (fun t _ => (hw' t).symm) k).hom) :=
    ⟨ContinuousMap.Homotopy.mk ⟨Hfun, hHcont⟩ hH0 hH1⟩
  have hmap := ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic
    (ModuleCat.of ℤ ℤ) n hhom
  rw [TopCat.ofHom_hom, TopCat.ofHom_hom] at hmap
  rw [hmap]

/-- Naturality reduction along one equivariant curve map: if the Borel section
difference on a smooth connected projective curve `C` at two fixed points is an
integer multiple of the fibre inclusion of its integral fundamental class, then
the corresponding Borel section difference on the target at the image points
lies in the fibre subgroup generated by ordinary fibre curve classes. -/
@[blueprint "borel_curve_section_diff_mem_fibre"]
theorem borelCurveSectionDiff_mem_fibre
    {W C : Over Base} [MulAction ℂˣ (ComplexPoint W)] [MulAction ℂˣ (ComplexPoint C)]
    [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (f : C ⟶ W)
    (hf : ∀ (t : ℂˣ) (c : ComplexPoint C),
      Point.continuousMap f (t • c) = t • Point.continuousMap f c)
    {a a' : ComplexPoint C} (ha : ∀ t : ℂˣ, t • a = a) (ha' : ∀ t : ℂˣ, t • a' = a')
    (hw : ∀ t : ℂˣ, t • Point.continuousMap f a = Point.continuousMap f a)
    (hw' : ∀ t : ℂˣ, t • Point.continuousMap f a' = Point.continuousMap f a')
    (σ : ↑(AlgebraicTopology.Singular.Homology ℤ
      (borelApproximation PUnit.{1} 2) 2)) (m : ℤ)
    (hcurve :
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} a)
            (fun t _ => (ha t).symm) 2)).hom σ -
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} a')
            (fun t _ => (ha' t).symm) 2)).hom σ =
        m • (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
            (borelFibreInclusion (ComplexPoint C) 2)).hom
            (Classical.choose (integral_complex_fundamental_class 1 C))) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map
        (borelApproximationMap (ContinuousMap.const PUnit.{1} (Point.continuousMap f a))
          (fun t _ => (hw t).symm) 2)).hom σ -
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map
        (borelApproximationMap (ContinuousMap.const PUnit.{1} (Point.continuousMap f a'))
          (fun t _ => (hw' t).symm) 2)).hom σ
      ∈ (AddSubgroup.closure
        { h : borelGeneratedCurveSubgroup W | ∃ (C' : Over Base)
            (_ : SmoothOfRelativeDimension 1 C'.hom)
            (_ : IsProjective C'.hom)
            (_ : ConnectedSpace C'.left) (f' : C' ⟶ W),
          (h.1 : ↑(AlgebraicTopology.Singular.Homology ℤ
              (borelApproximation (ComplexPoint W) 2) 2)) =
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ ℤ)).map
                (TopCat.ofHom (Point.continuousMap f') ≫
                  borelFibreInclusion (ComplexPoint W) 2)).hom
                (Classical.choose (integral_complex_fundamental_class 1 C')) }).map
        (borelGeneratedCurveSubgroup W).subtype := by
  have hsec : ∀ (x : ComplexPoint C) (hx : ∀ t : ℂˣ, t • x = x)
      (hxW : ∀ t : ℂˣ, t • Point.continuousMap f x = Point.continuousMap f x),
      borelApproximationMap (ContinuousMap.const PUnit.{1} x)
          (fun t _ => (hx t).symm) 2 ≫
        borelApproximationMap (Point.continuousMap f) hf 2 =
        borelApproximationMap (ContinuousMap.const PUnit.{1} (Point.continuousMap f x))
          (fun t _ => (hxW t).symm) 2 := by
    intro x hx hxW
    ext z
    induction z using TauCeti.BalancedProduct.ind with
    | h e p =>
      show borelApproximationMap (Point.continuousMap f) hf 2
          (borelApproximationMap (ContinuousMap.const PUnit.{1} x)
            (fun t _ => (hx t).symm) 2 (TauCeti.BalancedProduct.mk ℂˣ e p)) =
        borelApproximationMap (ContinuousMap.const PUnit.{1} (Point.continuousMap f x))
          (fun t _ => (hxW t).symm) 2 (TauCeti.BalancedProduct.mk ℂˣ e p)
      have h1 : borelApproximationMap (ContinuousMap.const PUnit.{1} x)
            (fun t _ => (hx t).symm) 2 (TauCeti.BalancedProduct.mk ℂˣ e p) =
          TauCeti.BalancedProduct.mk ℂˣ e x :=
        borelApproximationMap_mk _ _ _ _ _
      have h2 : borelApproximationMap (Point.continuousMap f) hf 2
            (TauCeti.BalancedProduct.mk ℂˣ e x) =
          TauCeti.BalancedProduct.mk ℂˣ e (Point.continuousMap f x) :=
        borelApproximationMap_mk _ _ _ _ _
      have h3 : borelApproximationMap
            (ContinuousMap.const PUnit.{1} (Point.continuousMap f x))
            (fun t _ => (hxW t).symm) 2 (TauCeti.BalancedProduct.mk ℂˣ e p) =
          TauCeti.BalancedProduct.mk ℂˣ e (Point.continuousMap f x) :=
        borelApproximationMap_mk _ _ _ _ _
      rw [h1, h2, h3]
  have hsec_a : ∀ y : ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation PUnit.{1} 2) 2),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (Point.continuousMap f) hf 2)).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} a)
            (fun t _ => (ha t).symm) 2)).hom y) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} (Point.continuousMap f a))
            (fun t _ => (hw t).symm) 2)).hom y := by
    intro y
    have hmap := congrArg
      (fun g => (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map g).hom) (hsec a ha hw)
    have happ := LinearMap.congr_fun hmap y
    rw [Functor.map_comp] at happ
    simpa using happ
  have hsec_a' : ∀ y : ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation PUnit.{1} 2) 2),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (Point.continuousMap f) hf 2)).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} a')
            (fun t _ => (ha' t).symm) 2)).hom y) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} (Point.continuousMap f a'))
            (fun t _ => (hw' t).symm) 2)).hom y := by
    intro y
    have hmap := congrArg
      (fun g => (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map g).hom) (hsec a' ha' hw')
    have happ := LinearMap.congr_fun hmap y
    rw [Functor.map_comp] at happ
    simpa using happ
  have hfibre_el : ∀ z : ↑(AlgebraicTopology.Singular.Homology ℤ
        (TopCat.of (ComplexPoint C)) 2),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (Point.continuousMap f) hf 2)).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelFibreInclusion (ComplexPoint C) 2)).hom z) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (Point.continuousMap f) ≫
            borelFibreInclusion (ComplexPoint W) 2)).hom z := by
    intro z
    have hmap := congrArg
      (fun g => (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map g).hom)
      (borelFibreInclusion_borelApproximationMap_comp (Point.continuousMap f) hf 2)
    have happ := LinearMap.congr_fun hmap z
    rw [Functor.map_comp] at happ
    simpa using happ
  have hdiff :
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} (Point.continuousMap f a))
            (fun t _ => (hw t).symm) 2)).hom σ -
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} (Point.continuousMap f a'))
            (fun t _ => (hw' t).symm) 2)).hom σ =
        m • (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom (Point.continuousMap f) ≫
              borelFibreInclusion (ComplexPoint W) 2)).hom
            (Classical.choose (integral_complex_fundamental_class 1 C)) := by
    have hpush := congrArg
      (fun z => (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (Point.continuousMap f) hf 2)).hom z) hcurve
    simp only [map_sub, map_zsmul, hsec_a, hsec_a', hfibre_el] at hpush
    exact hpush
  have hgen_mem :
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (Point.continuousMap f) ≫
            borelFibreInclusion (ComplexPoint W) 2)).hom
          (Classical.choose (integral_complex_fundamental_class 1 C))
        ∈ borelGeneratedCurveSubgroup W := by
    apply AddSubgroup.subset_closure
    left
    exact ⟨C, inferInstance, inferInstance, inferInstance, f, rfl⟩
  let genH : borelGeneratedCurveSubgroup W :=
    ⟨(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (Point.continuousMap f) ≫
          borelFibreInclusion (ComplexPoint W) 2)).hom
        (Classical.choose (integral_complex_fundamental_class 1 C)), hgen_mem⟩
  have hgen_fibre : genH ∈ AddSubgroup.closure
      { h : borelGeneratedCurveSubgroup W | ∃ (C' : Over Base)
          (_ : SmoothOfRelativeDimension 1 C'.hom)
          (_ : IsProjective C'.hom)
          (_ : ConnectedSpace C'.left) (f' : C' ⟶ W),
        (h.1 : ↑(AlgebraicTopology.Singular.Homology ℤ
            (borelApproximation (ComplexPoint W) 2) 2)) =
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
              (TopCat.ofHom (Point.continuousMap f') ≫
                borelFibreInclusion (ComplexPoint W) 2)).hom
              (Classical.choose (integral_complex_fundamental_class 1 C')) } :=
    AddSubgroup.subset_closure
      ⟨C, inferInstance, inferInstance, inferInstance, f, rfl⟩
  refine ⟨m • genH, zsmul_mem hgen_fibre m, ?_⟩
  show ((m • genH : borelGeneratedCurveSubgroup W) :
      ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation (ComplexPoint W) 2) 2)) = _
  rw [AddSubgroup.coe_zsmul]
  exact hdiff.symm

/-- On the standard weight-one projective line, the difference of the Borel section
classes at any two `T`-fixed complex points is an integer multiple of the fibre
inclusion of the integral fundamental class. This is the universal case, with no
master-blowup geometry. -/
@[blueprint "borel_standard_projective_line_section_diff"]
theorem borelStandardProjectiveLineSectionDiff :
    letI : ModObj (Grp.X Ttor) Pline :=
      projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : SmoothOfRelativeDimension 1 (Pline).hom :=
      projective_space_smooth_relative_dimension 1
    letI : IsProjective (Pline).hom := by
      have h := projectiveSpace_base_projective (𝟙 Base) complexSpecIdentity_isProjective 1
      simpa using h
    letI : ConnectedSpace (Pline).left := projective_line_connected
    ∀ {a a' : ComplexPoint Pline} (ha : ∀ t : ℂˣ, t • a = a)
      (ha' : ∀ t : ℂˣ, t • a' = a')
      (σ : ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation PUnit.{1} 2) 2)),
      ∃ m : ℤ,
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
            (borelApproximationMap (ContinuousMap.const PUnit.{1} a)
              (fun t _ => (ha t).symm) 2)).hom σ -
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
            (borelApproximationMap (ContinuousMap.const PUnit.{1} a')
              (fun t _ => (ha' t).symm) 2)).hom σ =
          m • (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
              (borelFibreInclusion (ComplexPoint Pline) 2)).hom
              (Classical.choose (integral_complex_fundamental_class 1 Pline)) := by
  refine fun {a a'} ha ha' σ => ?_
  letI : ModObj (Grp.X Ttor) Pline :=
    projectiveLineChartAction (k := ℂ) (index := Fin 1)
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : SmoothOfRelativeDimension 1 (Pline).hom :=
    projective_space_smooth_relative_dimension 1
  letI : IsProjective (Pline).hom := by
    have h := projectiveSpace_base_projective (𝟙 Base) complexSpecIdentity_isProjective 1
    simpa using h
  letI : ConnectedSpace (Pline).left := projective_line_connected
  letI : ContinuousSMul ℂˣ (ComplexPoint Pline) := complexPoint_continuousSMul Pline
  have hproj := borelSectionDifference_projection_eq_zero ha ha' 2 2 σ
  obtain ⟨w, hw⟩ := borelH2KernelEqFibreImage _ hproj
  obtain ⟨m, hm⟩ := curveFundamentalClassH2Generates w
  refine ⟨m, hw.trans ?_⟩
  rw [hm]
  exact map_zsmul _ _ _

/-- Geometric connectivity of the `T`-fixed complex points of the master blowup:
any two are joined by a chain whose steps are paths through fixed points or
`T`-equivariant maps from the standard weight-one projective line sending fixed
points to the endpoints. No homology is used here. -/
@[blueprint "master_fixed_points_eqvgen_connected"]
theorem masterFixedPointsEqvGenConnected
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Ttor) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ModObj (Grp.X Ttor) Pline :=
      projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (w : ComplexPoint W[X,I]) (hw : ∀ t : ℂˣ, t • w = w)
      (w' : ComplexPoint W[X,I]) (hw' : ∀ t : ℂˣ, t • w' = w'),
      Relation.EqvGen (fun u v : ComplexPoint W[X,I] =>
        (∃ gam : C(unitInterval, ComplexPoint W[X,I]), gam 0 = u ∧ gam 1 = v ∧
          ∀ (s : unitInterval) (t : ℂˣ), t • gam s = gam s)
        ∨ ∃ (f : Pline ⟶ W[X,I]) (a a' : ComplexPoint Pline),
            (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
            (∀ (t : ℂˣ) (c : ComplexPoint Pline),
              Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
            Point.continuousMap f a = u ∧ Point.continuousMap f a' = v) w w' := by
  refine fun w hw w' hw' => ?_
  letI : ModObj (Grp.X Ttor) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ModObj (Grp.X Ttor) Pline :=
    projectiveLineChartAction (k := ℂ) (index := Fin 1)
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have htoInf : ∀ (u : ComplexPoint W[X,I]) (hu : ∀ t : ℂˣ, t • u = u),
      ∃ x0 : ComplexPoint X, Relation.EqvGen (fun u v : ComplexPoint W[X,I] =>
        (∃ gam : C(unitInterval, ComplexPoint W[X,I]), gam 0 = u ∧ gam 1 = v ∧
          ∀ (s : unitInterval) (t : ℂˣ), t • gam s = gam s)
        ∨ ∃ (f : Pline ⟶ W[X,I]) (a a' : ComplexPoint Pline),
            (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
            (∀ (t : ℂˣ) (c : ComplexPoint Pline),
              Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
            Point.continuousMap f a = u ∧ Point.continuousMap f a' = v)
        u (Point.continuousMap g.infinityComponent x0) := by
    intro u hu
    rcases masterFixedPointClassification X I g u hu with (⟨x0, rfl⟩ | ⟨x', rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨x0, Relation.EqvGen.refl _⟩
    · obtain ⟨x0, x'0, hx'0, hx0out⟩ := masterOutsideSpecialPoint X I r hr hcodim
      have hpath : Relation.EqvGen (fun u v : ComplexPoint W[X,I] =>
            (∃ gam : C(unitInterval, ComplexPoint W[X,I]), gam 0 = u ∧ gam 1 = v ∧
              ∀ (s : unitInterval) (t : ℂˣ), t • gam s = gam s)
            ∨ ∃ (f : Pline ⟶ W[X,I]) (a a' : ComplexPoint Pline),
                (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
                (∀ (t : ℂˣ) (c : ComplexPoint Pline),
                  Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
                Point.continuousMap f a = u ∧ Point.continuousMap f a' = v)
          (Point.continuousMap g.special x') (Point.continuousMap g.special x'0) := by
        obtain ⟨gam, hg0, hg1, hgfix⟩ := masterSpecialFixedPaths X I r hr hcodim g x' x'0
        exact Relation.EqvGen.rel _ _ (Or.inl ⟨gam, hg0, hg1, hgfix⟩)
      have hx0out' : (Point.continuousMap
            (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X) x'0).underlying ∉
          Set.range I.subschemeι := by
        rw [hx'0]
        exact hx0out
      obtain ⟨f, a, a', ha, ha', hf, hfa, hfa'⟩ :=
        masterSpecialFibreStep X I g x'0 hx0out'
      rw [hx'0] at hfa'
      have hstep : Relation.EqvGen (fun u v : ComplexPoint W[X,I] =>
            (∃ gam : C(unitInterval, ComplexPoint W[X,I]), gam 0 = u ∧ gam 1 = v ∧
              ∀ (s : unitInterval) (t : ℂˣ), t • gam s = gam s)
            ∨ ∃ (f : Pline ⟶ W[X,I]) (a a' : ComplexPoint Pline),
                (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
                (∀ (t : ℂˣ) (c : ComplexPoint Pline),
                  Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
                Point.continuousMap f a = u ∧ Point.continuousMap f a' = v)
          (Point.continuousMap g.special x'0)
          (Point.continuousMap g.infinityComponent x0) :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨f, a, a', ha, ha', hf, hfa, hfa'⟩)
      exact ⟨x0, Relation.EqvGen.trans _ _ _ hpath hstep⟩
    · obtain ⟨f, a, a', ha, ha', hf, hfa, hfa'⟩ := masterCenterFibreStep X I g z
      exact ⟨Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) z,
        Relation.EqvGen.rel _ _ (Or.inr ⟨f, a, a', ha, ha', hf, hfa, hfa'⟩)⟩
  obtain ⟨x0, hx0⟩ := htoInf w hw
  obtain ⟨x1, hx1⟩ := htoInf w' hw'
  have hinf : Relation.EqvGen (fun u v : ComplexPoint W[X,I] =>
        (∃ gam : C(unitInterval, ComplexPoint W[X,I]), gam 0 = u ∧ gam 1 = v ∧
          ∀ (s : unitInterval) (t : ℂˣ), t • gam s = gam s)
        ∨ ∃ (f : Pline ⟶ W[X,I]) (a a' : ComplexPoint Pline),
            (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
            (∀ (t : ℂˣ) (c : ComplexPoint Pline),
              Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
            Point.continuousMap f a = u ∧ Point.continuousMap f a' = v)
      (Point.continuousMap g.infinityComponent x0)
      (Point.continuousMap g.infinityComponent x1) := by
    obtain ⟨gam, hg0, hg1, hgfix⟩ := masterInfinityFixedPaths X I g x0 x1
    exact Relation.EqvGen.rel _ _ (Or.inl ⟨gam, hg0, hg1, hgfix⟩)
  exact Relation.EqvGen.trans _ _ _ hx0 (Relation.EqvGen.trans _ _ _ hinf (Relation.EqvGen.symm _ _ hx1))

set_option cleanup.letToHave false in
/-- On the Borel-generated curve subgroup of the master blowup, the difference of the
fixed-point section classes attached to any two `T`-fixed complex points lies in the subgroup
generated by ordinary fibre curve classes, for every integral Borel-point homology class. -/
@[blueprint "master_fixed_point_sectionClass_diff"]
theorem masterFixedPointSectionClassDiff
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Ttor) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    let H := borelGeneratedCurveSubgroup W[X,I]
    let fibreSubgroup : AddSubgroup H := AddSubgroup.closure
      { h : H | ∃ (C : Over Base) (_ : SmoothOfRelativeDimension 1 C.hom)
          (_ : IsProjective C.hom) (_ : ConnectedSpace C.left) (f : C ⟶ W[X,I]),
        (h.1 : ↑(AlgebraicTopology.Singular.Homology ℤ (borelApproximation (ComplexPoint W[X,I]) 2) 2)) =
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
              (TopCat.ofHom (Point.continuousMap f) ≫ borelFibreInclusion (ComplexPoint W[X,I]) 2)).hom
              (Classical.choose (integral_complex_fundamental_class 1 C)) }
    ∀ (w : ComplexPoint W[X,I]) (hw : ∀ t : ℂˣ, t • w = w)
      (w' : ComplexPoint W[X,I]) (hw' : ∀ t : ℂˣ, t • w' = w')
      (σ : ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation PUnit.{1} 2) 2)),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} w)
            (fun t _ => (hw t).symm) 2)).hom σ -
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} w')
            (fun t _ => (hw' t).symm) 2)).hom σ
        ∈ (fibreSubgroup).map H.subtype := by
  refine fun w hw w' hw' σ => ?_
  letI : ModObj (Grp.X Ttor) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : ModObj (Grp.X Ttor) Pline :=
    projectiveLineChartAction (k := ℂ) (index := Fin 1)
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : SmoothOfRelativeDimension 1 (Pline).hom :=
    projective_space_smooth_relative_dimension 1
  letI : IsProjective (Pline).hom := by
    have h := projectiveSpace_base_projective (𝟙 Base) complexSpecIdentity_isProjective 1
    simpa using h
  letI : ConnectedSpace (Pline).left := projective_line_connected
  have hRfixed : ∀ {u v : ComplexPoint W[X,I]},
      (fun u v : ComplexPoint W[X,I] =>
        (∃ gam : C(unitInterval, ComplexPoint W[X,I]), gam 0 = u ∧ gam 1 = v ∧
          ∀ (s : unitInterval) (t : ℂˣ), t • gam s = gam s)
        ∨ ∃ (f : Pline ⟶ W[X,I]) (a a' : ComplexPoint Pline),
            (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
            (∀ (t : ℂˣ) (c : ComplexPoint Pline),
              Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
            Point.continuousMap f a = u ∧ Point.continuousMap f a' = v) u v →
      (∀ t : ℂˣ, t • u = u) ∧ (∀ t : ℂˣ, t • v = v) := by
    intro u v huv
    rcases huv with ⟨gam, h0, h1, hfix⟩ | ⟨f, a, a', ha, ha', hf, hfa, hfa'⟩
    · constructor
      · intro t
        rw [← h0]
        exact hfix 0 t
      · intro t
        rw [← h1]
        exact hfix 1 t
    · constructor
      · intro t
        rw [← hfa, ← hf t a, ha t]
      · intro t
        rw [← hfa', ← hf t a', ha' t]
  have hfixed_iff : ∀ {u v : ComplexPoint W[X,I]},
      Relation.EqvGen (fun u v : ComplexPoint W[X,I] =>
        (∃ gam : C(unitInterval, ComplexPoint W[X,I]), gam 0 = u ∧ gam 1 = v ∧
          ∀ (s : unitInterval) (t : ℂˣ), t • gam s = gam s)
        ∨ ∃ (f : Pline ⟶ W[X,I]) (a a' : ComplexPoint Pline),
            (∀ t : ℂˣ, t • a = a) ∧ (∀ t : ℂˣ, t • a' = a') ∧
            (∀ (t : ℂˣ) (c : ComplexPoint Pline),
              Point.continuousMap f (t • c) = t • Point.continuousMap f c) ∧
            Point.continuousMap f a = u ∧ Point.continuousMap f a' = v) u v →
      ((∀ t : ℂˣ, t • u = u) ↔ ∀ t : ℂˣ, t • v = v) := by
    intro u v h
    induction h with
    | rel a b hab => exact ⟨fun _ => (hRfixed hab).2, fun _ => (hRfixed hab).1⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hconn := masterFixedPointsEqvGenConnected X I r hr hcodim g w hw w' hw'
  induction hconn with
  | rel u v huv =>
    rcases huv with ⟨gam, h0, h1, hfix⟩ | ⟨f, a, a', ha, ha', hf, hfa, hfa'⟩
    · have heq := borelSection_homology_eq_of_fixed_path hw hw' gam h0 h1 hfix 2 2 σ
      rw [heq, sub_self]
      exact zero_mem _
    · obtain ⟨m, hm⟩ := borelStandardProjectiveLineSectionDiff ha ha' σ
      have hwf : ∀ t : ℂˣ, t • Point.continuousMap f a = Point.continuousMap f a := by
        intro t
        rw [← hf t a, ha t]
      have hwf' : ∀ t : ℂˣ, t • Point.continuousMap f a' = Point.continuousMap f a' := by
        intro t
        rw [← hf t a', ha' t]
      have hmem := borelCurveSectionDiff_mem_fibre f hf ha ha' hwf hwf' σ m hm
      simp only [← hfa, ← hfa']
      exact hmem
  | refl u =>
    rw [sub_self]
    exact zero_mem _
  | symm u v _ ih =>
    have h := neg_mem (ih hw' hw)
    rwa [neg_sub] at h
  | trans u v x huv _ ih1 ih2 =>
    have hv : ∀ t : ℂˣ, t • v = v := (hfixed_iff huv).mp hw
    have hsum := add_mem (ih1 hw hv) (ih2 hv hw')
    rwa [sub_add_sub_cancel] at hsum

end HodgeAtoms
