module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.euler_degree_pullback_finite_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms.HilbertGraph

/-- The pairing of an invertible sheaf with the fundamental cycle of a prestable curve is the
finite sum, over the irreducible components of the curve, of the Euler degrees of its pullbacks
to the reduced irreducible components. -/
theorem prestableCurve_fundamentalCycle_pairing_eq_sum_components
    (C : Over (Spec (.of ℂ))) [PrestableFamily C.hom] [AlgebraicGeometry.IsNoetherian C.left]
    (M : InvertibleSheaf C.left) :
    oneCyclePairing C.hom M (imageCycle (𝟙 C.left)) =
      ∑ᶠ v : irreducibleComponents C.left,
        letI : (C.left.irreducibleComponent v.val v.property).Over (Spec (.of ℂ)) :=
          ⟨C.left.irreducibleComponentι v.val v.property ≫ C.hom⟩
        ((InvertibleSheaf.pullback
          (C.left.irreducibleComponentι v.val v.property)).obj M).eulerDegree ℂ := by
  classical
  letI : CompactSpace C.left := QuasiCompact.compactSpace_of_compactSpace C.hom
  have hpure : TauCeti.IsPureDimensional 1 C.left := by
    have hrel : PureRelativeDimension 1 C.hom :=
      PureRelativeDimension.of_syntomicOfRelativeDimension _
    exact ((pureRelativeDimension_iff_of_field C.hom).mp hrel).2
  have hclv : ∀ v : irreducibleComponents C.left,
      closure {v.property.1.genericPoint} = v.val := fun v =>
    v.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ v.property)
  have hheight : ∀ v : irreducibleComponents C.left,
      Order.height v.property.1.genericPoint = 1 := by
    intro v
    have hdim := (TauCeti.isPureDimensional_iff.mp hpure) v.val v.property
    have hh := TauCeti.height_eq_topologicalKrullDim_closure_singleton
      v.property.1.genericPoint
    rw [hclv v, hdim] at hh
    exact_mod_cast hh
  let pts : irreducibleComponents C.left → {x : C.left // Order.height x = 1} :=
    fun v => ⟨v.property.1.genericPoint, hheight v⟩
  have hsingle : ∀ (x : {x : C.left // Order.height x = 1}) (y' : C.left),
      (((curveEquivalence C.left).symm (Finsupp.single x 1)).1) y' =
        if y' = x.val then 1 else 0 := by
    intro x y'
    simp only [curveEquivalence, LinearEquiv.symm_symm]
    erw [LinearEquiv.ofBijective_apply, Finsupp.lsum_single]
    change (Function.locallyFinsuppWithin.single x.val (1 : ℤ)) y' = _
    rw [Function.locallyFinsuppWithin.single_apply]
  letI : Finite (irreducibleComponents C.left) :=
    finite_irreducibleComponents_of_isNoetherian
  letI : Fintype (irreducibleComponents C.left) := Fintype.ofFinite _
  have himg : imageCycle (𝟙 C.left) =
      (curveEquivalence C.left).symm (∑ v, Finsupp.single (pts v) 1) := by
    apply Subtype.ext
    ext y'
    let ev : oneCycleGroup C.left →+ ℤ :=
      { toFun := fun z => z.1 y'
        map_zero' := by simp
        map_add' := by intro a b; simp }
    have hev : ∀ z : oneCycleGroup C.left, z.1 y' = ev z := fun z => rfl
    rw [imageCycle_apply, hev, map_sum, map_sum]
    simp only [Scheme.Hom.residueDegree_id, Nat.cast_one, ← hev, hsingle]
    by_cases hcond : closure {y'} ∈ irreducibleComponents C.left ∧ Order.height y' = 1
    · have hS : {x : C.left | (𝟙 C.left) x = y' ∧ closure {x} ∈ irreducibleComponents C.left ∧
          Order.height x = 1 ∧ Order.height ((𝟙 C.left) x) = 1} = {y'} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · intro h
          exact h.1
        · intro h
          subst h
          exact ⟨rfl, hcond.1, hcond.2, hcond.2⟩
      rw [hS, finsum_mem_singleton]
      let v0 : irreducibleComponents C.left := ⟨closure {y'}, hcond.1⟩
      have hgen0 : v0.property.1.genericPoint = y' := by
        have h1 : IsGenericPoint y' (closure {y'}) := isGenericPoint_def.mpr rfl
        have h2 : IsGenericPoint v0.property.1.genericPoint (closure {y'}) :=
          v0.property.1.isGenericPoint_genericPoint isClosed_closure
        exact h2.eq h1
      rw [Finset.sum_eq_single v0]
      · show (1 : ℤ) = if y' = v0.property.1.genericPoint then 1 else 0
        rw [if_pos hgen0.symm]
      · intro v _ hvne
        by_cases hv : y' = (pts v).val
        · exfalso
          apply hvne
          apply Subtype.ext
          show v.val = closure {y'}
          have hvv : (pts v).val = v.property.1.genericPoint := rfl
          rw [← hclv v, hv, hvv]
        · rw [if_neg hv]
      · intro hv0
        simp at hv0
    · have hS : {x : C.left | (𝟙 C.left) x = y' ∧ closure {x} ∈ irreducibleComponents C.left ∧
          Order.height x = 1 ∧ Order.height ((𝟙 C.left) x) = 1} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        apply hcond
        obtain ⟨hxy, hxc, hxh, -⟩ := hx
        have hxy' : x = y' := hxy
        subst hxy'
        exact ⟨hxc, hxh⟩
      rw [hS]
      simp only [finsum_mem_empty]
      symm
      apply Finset.sum_eq_zero
      intro v _
      by_cases hv : y' = (pts v).val
      · exfalso
        apply hcond
        have hvv : (pts v).val = v.property.1.genericPoint := rfl
        constructor
        · rw [hv, hvv, hclv v]
          exact v.property
        · rw [hv, hvv]
          exact hheight v
      · rw [if_neg hv]
  rw [himg, map_sum, map_sum, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro v _
  let Cc := C.left.irreducibleComponent v.val v.property
  let ι := C.left.irreducibleComponentι v.val v.property
  letI : Cc.Over (Spec (.of ℂ)) := ⟨ι ≫ C.hom⟩
  obtain ⟨ν, hCc, -, -, -, -, -⟩ :=
    component_generic_normalization_is_modification ℂ C.hom v.property
  haveI : Cc.IsCurveOver ℂ := hCc
  have hgen : ι.base (genericPoint Cc) = v.property.1.genericPoint := by
    have h1 : IsGenericPoint (ι.base (genericPoint Cc)) v.val := by
      have h := ι.isClosedEmbedding.closure_image_eq ({genericPoint Cc} : Set Cc)
      rw [Set.image_singleton] at h
      rw [isGenericPoint_def]
      calc closure {ι.base (genericPoint Cc)} = Set.range ι.base := by
            rw [h, (genericPoint_spec Cc).def, Set.image_univ]
        _ = v.val := Stacks.AlgebraicGeometry.range_irreducibleComponentι C.left v.val v.property
    exact h1.eq (v.property.1.isGenericPoint_genericPoint
      (isClosed_of_mem_irreducibleComponents _ v.property))
  have hterm := oneCyclePairing_single_eq_eulerDegree C.hom M
    v.property.1.genericPoint (hheight v) Cc ι rfl hgen
  exact hterm

/-- On a prestable curve, the degree pairing of the identity image cycle is the Euler degree. -/
@[blueprint "prestable_curve_fundamental_cycle_pairing"]
theorem prestableCurve_fundamentalCycle_pairing
    (C : Over (Spec (.of ℂ))) [PrestableFamily C.hom] [AlgebraicGeometry.IsNoetherian C.left]
    (M : InvertibleSheaf C.left) :
    oneCyclePairing C.hom M (imageCycle (𝟙 C.left)) =
      M.eulerDegree ℂ := by
  classical
  letI : Finite (irreducibleComponents C.left) :=
    finite_irreducibleComponents_of_isNoetherian
  letI : Fintype (irreducibleComponents C.left) := Fintype.ofFinite _
  have hsum : M.eulerDegree ℂ =
      ∑ v : irreducibleComponents C.left,
        let g := C.left.fromSpecResidueField v.property.1.genericPoint
        letI : g.normalization.Over (Spec (.of ℂ)) := ⟨g.fromNormalization ≫ C.hom⟩
        ((InvertibleSheaf.pullback g.fromNormalization).obj M).eulerDegree ℂ :=
    nodal_euler_degree_sum_normalizations ℂ C.left C.hom M
  rw [prestableCurve_fundamentalCycle_pairing_eq_sum_components C M, hsum,
    finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro v _
  show (letI : (C.left.irreducibleComponent v.val v.property).Over (Spec (.of ℂ)) :=
        ⟨C.left.irreducibleComponentι v.val v.property ≫ C.hom⟩
      ((InvertibleSheaf.pullback
        (C.left.irreducibleComponentι v.val v.property)).obj M).eulerDegree ℂ) =
    (letI : (C.left.fromSpecResidueField v.property.1.genericPoint).normalization.Over
        (Spec (.of ℂ)) :=
      ⟨(C.left.fromSpecResidueField v.property.1.genericPoint).fromNormalization ≫ C.hom⟩
     ((InvertibleSheaf.pullback
       (C.left.fromSpecResidueField v.property.1.genericPoint).fromNormalization).obj
         M).eulerDegree ℂ)
  let Cc := C.left.irreducibleComponent v.val v.property
  let ι := C.left.irreducibleComponentι v.val v.property
  letI : Cc.Over (Spec (.of ℂ)) := ⟨ι ≫ C.hom⟩
  let g := C.left.fromSpecResidueField v.property.1.genericPoint
  letI : QuasiCompact g := by infer_instance
  letI : QuasiSeparated g := by infer_instance
  let N := g.normalization
  letI : N.Over (Spec (.of ℂ)) := ⟨g.fromNormalization ≫ C.hom⟩
  obtain ⟨ν, hCc, hN, hfin, hmod, hover, hfac⟩ :=
    component_generic_normalization_is_modification ℂ C.hom v.property
  haveI : Cc.IsCurveOver ℂ := hCc
  haveI : N.IsCurveOver ℂ := hN
  haveI : IsFinite ν := hfin
  haveI : IsModification ν := hmod
  haveI : ν.IsOver (Spec (.of ℂ)) := hover
  have hmoddeg :=
    HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.eulerDegree_pullback_of_isModification
      ℂ ν ((InvertibleSheaf.pullback ι).obj M)
  have hcomp : ((InvertibleSheaf.pullback g.fromNormalization).obj M).eulerDegree ℂ
      = ((InvertibleSheaf.pullback ν).obj
        ((InvertibleSheaf.pullback ι).obj M)).eulerDegree ℂ := by
    have e2 : ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback ι).obj M)).obj ≅
        ((InvertibleSheaf.pullback g.fromNormalization).obj M).obj :=
      hfac ▸ (Scheme.Modules.pullbackComp ν ι).app M.obj
    have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback g.fromNormalization).obj M) =
        LineBundleClass.mk ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback ι).obj M)) :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨e2.symm⟩
    simp only [← LineBundleClass.eulerDegree_mk, hmk]
  exact (hcomp.trans hmoddeg).symm

end HodgeAtoms.HilbertGraph
