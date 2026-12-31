module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.congr
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.is_closed
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree.api
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.curveEquivalence_apply
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum BigOperators

namespace HodgeAtoms

open HodgeAtoms.Stack
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (curveEquivalence oneCycleGroup)

/-- An isomorphism of schemes preserves the height of a point. -/
theorem height_eq_of_schemeIso {A B : Scheme.{0}} (φ : A ≅ B) (a : A) :
    Order.height (φ.hom.base a) = Order.height a := by
  let hOIso : A ≃o B :=
    { toEquiv := φ.hom.homeomorph.toEquiv
      map_rel_iff' := fun {a b} => by
        simp only [Scheme.le_iff_specializes]
        exact ⟨fun h => by
          have h' : φ.hom.homeomorph b ⤳ φ.hom.homeomorph a := h
          have h'' := h'.map φ.hom.homeomorph.symm.continuous
          rwa [φ.hom.homeomorph.symm_apply_apply,
            φ.hom.homeomorph.symm_apply_apply] at h'',
          fun h => h.map φ.hom.homeomorph.continuous⟩ }
  exact Order.height_orderIso hOIso a

/-- Composing a morphism with an isomorphism of schemes does not change residue degrees. -/
theorem residueDegree_comp_iso {X Y0 Y1 : Scheme.{0}} (f : X ⟶ Y0) (e0 : Y0 ≅ Y1) (x : X) :
    (f ≫ e0.hom).residueDegree x = f.residueDegree x := by
  unfold Scheme.Hom.residueDegree
  letI : Algebra (Y1.residueField ((f ≫ e0.hom) x)) (X.residueField x) :=
    (Scheme.Hom.residueFieldMap (f ≫ e0.hom) x).hom.toAlgebra
  letI : Algebra (Y0.residueField (f x)) (X.residueField x) :=
    (Scheme.Hom.residueFieldMap f x).hom.toAlgebra
  change Module.finrank (Y1.residueField ((f ≫ e0.hom) x)) (X.residueField x) =
    Module.finrank (Y0.residueField (f x)) (X.residueField x)
  haveI : IsIso e0.hom := e0.isIso_hom
  let i : Y1.residueField ((f ≫ e0.hom) x) ≃+* Y0.residueField (f x) :=
    (asIso (e0.hom.residueFieldMap (f x))).commRingCatIsoToRingEquiv
  refine Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) ?_
  ext a
  change (f.residueFieldMap x).hom (((e0.hom.residueFieldMap (f x)).hom) a) =
    ((f ≫ e0.hom).residueFieldMap x).hom a
  rw [Scheme.residueFieldMap_comp]
  rfl

/-- Postcomposition by an isomorphism of targets permutes the coefficients of the point-image
one-cycle along the inverse image on points. -/
theorem markedMapPointImageCycle_postcomp_iso
    {A B : Scheme.{0}} (fA : A ⟶ Spec (.of ℂ)) [IsProper fA]
    (fB : B ⟶ Spec (.of ℂ)) [IsProper fB]
    (φ : A ≅ B) (hφ : φ.hom ≫ fB = fA)
    (θ : pullback fA (𝟙 (Spec (.of ℂ))) ⟶ pullback fB (𝟙 (Spec (.of ℂ))))
    (hθ : θ ≫ pullback.snd fB (𝟙 (Spec (.of ℂ))) =
      pullback.snd fA (𝟙 (Spec (.of ℂ))))
    (hθfst : θ ≫ pullback.fst fB (𝟙 (Spec (.of ℂ))) =
      pullback.fst fA (𝟙 (Spec (.of ℂ))) ≫ φ.hom)
    (n : ℕ) (η : Stack.MarkedMapObject fA (𝟙 (Spec (.of ℂ))) n) (y : B) :
    (markedMapPointImageCycle fB
        (⟨⟨(PrestableMap.postcompFunctor (n := n) θ hθ).obj η.of.obj,
          η.of.property⟩⟩ : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n)).1 y =
      (markedMapPointImageCycle fA η).1 (φ.inv.base y) := by
  classical
  let η' : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n :=
    ⟨⟨(PrestableMap.postcompFunctor (n := n) θ hθ).obj η.of.obj,
      η.of.property⟩⟩
  change (markedMapPointImageCycle fB η').1 y =
    (markedMapPointImageCycle fA η).1 (φ.inv.base y)
  let Csrc := η.of.obj.curve.total
  let π : Csrc ⟶ Spec (.of ℂ) := η.of.obj.curve.toBase
  letI hPF : PrestableFamily π := η.of.obj.curve.prestableFamily
  letI hNoeth : IsNoetherian Csrc :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  let f : Csrc ⟶ A := η.of.obj.map ≫ pullback.fst fA (𝟙 (Spec (.of ℂ)))
  let g1 : Csrc ⟶ B := (η.of.obj.map ≫ θ) ≫ pullback.fst fB (𝟙 (Spec (.of ℂ)))
  have hcycleA : markedMapPointImageCycle fA η = imageCycle (f : Csrc ⟶ A) := by
    apply Subtype.ext
    rfl
  have hcycleB1 : markedMapPointImageCycle fB η' = imageCycle g1 := by
    apply Subtype.ext
    rfl
  have hg1 : g1 = f ≫ φ.hom := by
    dsimp only [g1, f]
    rw [Category.assoc, hθfst, ← Category.assoc]
  have hcycleB : markedMapPointImageCycle fB η' =
      imageCycle ((f ≫ φ.hom) : Csrc ⟶ B) := by
    rw [hcycleB1]
    exact congrArg (fun g : Csrc ⟶ B => imageCycle g) hg1
  have hφinv_hom : ∀ z : A, φ.inv.base (φ.hom.base z) = z := fun z => by
    change (φ.hom ≫ φ.inv).base z = z
    rw [φ.hom_inv_id]
    rfl
  have hφhom_inv : ∀ z : B, φ.hom.base (φ.inv.base z) = z := fun z => by
    change (φ.inv ≫ φ.hom).base z = z
    rw [φ.inv_hom_id]
    rfl
  have hheight : ∀ z : A, Order.height (φ.hom.base z) = Order.height z :=
    fun z => height_eq_of_schemeIso φ z
  rw [hcycleB, hcycleA]
  rw [imageCycle_apply ((f ≫ φ.hom) : Csrc ⟶ B) y,
    imageCycle_apply (f : Csrc ⟶ A) (φ.inv.base y)]
  rw [finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun c => ?_
  have hres : (f ≫ φ.hom).residueDegree c = f.residueDegree c :=
    residueDegree_comp_iso f φ c
  have hcomp_point : (f ≫ φ.hom) c = φ.hom (f c) :=
    Scheme.Hom.comp_apply f φ.hom c
  have hcond : ((f ≫ φ.hom) c = y ∧ closure {c} ∈ irreducibleComponents Csrc ∧
      Order.height c = 1 ∧ Order.height ((f ≫ φ.hom) c) = 1) ↔
    (f c = φ.inv.base y ∧ closure {c} ∈ irreducibleComponents Csrc ∧
      Order.height c = 1 ∧ Order.height (f c) = 1) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨?_, h2, h3, ?_⟩
      · rw [hcomp_point] at h1
        have h := congrArg φ.inv.base h1
        change φ.inv.base (φ.hom.base (f c)) = φ.inv.base y at h
        rw [hφinv_hom (f c)] at h
        exact h
      · have h4' : Order.height (φ.hom (f c)) = 1 := hcomp_point ▸ h4
        change Order.height (φ.hom.base (f c)) = 1 at h4'
        exact (hheight (f c)).symm.trans h4'
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨?_, h2, h3, ?_⟩
      · rw [hcomp_point, h1, hφhom_inv y]
      · rw [hcomp_point]
        change Order.height (φ.hom.base (f c)) = 1
        rw [hheight (f c), h4]
  by_cases hP : f c = φ.inv.base y ∧ closure {c} ∈ irreducibleComponents Csrc ∧
      Order.height c = 1 ∧ Order.height (f c) = 1
  · have hP' : (f ≫ φ.hom) c = y ∧ closure {c} ∈ irreducibleComponents Csrc ∧
        Order.height c = 1 ∧ Order.height ((f ≫ φ.hom) c) = 1 := hcond.mpr hP
    simp only [Set.indicator, Set.mem_setOf_eq, if_pos hP', if_pos hP, hres]
  · have hP' : ¬ ((f ≫ φ.hom) c = y ∧ closure {c} ∈ irreducibleComponents Csrc ∧
        Order.height c = 1 ∧ Order.height ((f ≫ φ.hom) c) = 1) :=
      fun h => hP (hcond.mp h)
    simp only [Set.indicator, Set.mem_setOf_eq, if_neg hP', if_neg hP]

end HodgeAtoms
