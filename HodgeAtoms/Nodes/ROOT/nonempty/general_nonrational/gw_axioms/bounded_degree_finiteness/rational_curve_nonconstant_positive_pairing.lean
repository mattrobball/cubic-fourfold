module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import TauCeti.RingTheory.Nagata
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.def.geometry.ample_integral_curve_positive_euler_degree
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.ResidueDegree
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

@[blueprint "rational_curve_nonconstant_positive_pairing"]
theorem rationalCurveNonconstantPositivePairing
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (C : Over (Spec (.of ℂ)))
    (hC : letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩; C.left.IsCurveOver ℂ)
    [AlgebraicGeometry.IsNoetherian C.left] (g : C ⟶ Y.over)
    (hg : ¬ ∃ y : Y.scheme, ∀ x : C.left, g.left x = y) :
    0 < cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.structureMap A
      (imageCycle g.left) := by
  classical
  haveI : IsAlgClosed ℂ := Complex.isAlgClosed
  letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
  haveI : C.left.IsCurveOver ℂ := hC
  have hg_over : g.left ≫ Y.structureMap = C.left ↘ Spec (.of ℂ) := g.w
  haveI : IsProper g.left := by
    have hcomp : IsProper (g.left ≫ Y.structureMap) := by
      rw [hg_over]
      infer_instance
    exact IsProper.of_comp g.left Y.structureMap
  let η : C.left := genericPoint C.left
  let y : Y.scheme := g.left η
  have hgen : IsGenericPoint η (Set.univ : Set C.left) := genericPoint_spec C.left
  have hηheight : Order.height η = 1 := by
    have h := TauCeti.height_eq_topologicalKrullDim_closure_singleton η
    rw [hgen.def, (Homeomorph.Set.univ C.left).isHomeomorph.topologicalKrullDim_eq,
      Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := ℂ)] at h
    exact_mod_cast h
  have hyle : Order.height y ≤ 1 :=
    hηheight ▸ SpecializingMap.height_apply_le_height g.left.isClosedMap.specializingMap η
  have hcomp : ∀ x : C.left, closure {x} ∈ irreducibleComponents C.left → x = η := by
    intro x hx
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hx
    exact IsGenericPoint.eq (x := x) hx hgen
  have hcoef : ∀ y' : Y.scheme, (imageCycle g.left).1 y' =
      if y' = y ∧ Order.height y = 1 then (g.left.residueDegree η : ℤ) else 0 := by
    intro y'
    rw [Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle_apply]
    split_ifs with h
    · obtain ⟨rfl, h1⟩ := h
      have hS : {x : C.left | g.left x = y ∧ closure {x} ∈ irreducibleComponents C.left ∧
          Order.height x = 1 ∧ Order.height (g.left x) = 1} = {η} := by
        ext x
        constructor
        · rintro ⟨-, hc, -, -⟩
          exact hcomp x hc
        · rintro rfl
          refine ⟨rfl, ?_, hηheight, h1⟩
          rw [hgen.def, irreducibleComponents_eq_singleton]
          rfl
      rw [hS, finsum_mem_singleton]
    · have hS : {x : C.left | g.left x = y' ∧ closure {x} ∈ irreducibleComponents C.left ∧
          Order.height x = 1 ∧ Order.height (g.left x) = 1} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxy, hc, -, h2⟩
        obtain rfl := hcomp x hc
        exact h ⟨hxy.symm, h2⟩
      rw [hS, finsum_mem_empty]
  have hy1 : Order.height y = 1 := by
    by_contra hyne
    have hy0 : Order.height y = 0 := Order.lt_one_iff.1 (lt_of_le_of_ne hyle hyne)
    have hmin : IsMin y := Order.height_eq_zero.1 hy0
    have hcl : IsClosed ({y} : Set Y.scheme) := by
      rw [← closure_subset_iff_isClosed]
      intro z hz
      have hs : y ⤳ z := specializes_iff_mem_closure.2 hz
      exact (Specializes.antisymm (hmin (show z ≤ y from hs)) hs).eq
    have hgy : ∀ x, g.left x = y := by
      intro x
      have hs : y ⤳ g.left x := (hgen.specializes (Set.mem_univ x)).map g.left.continuous
      have hmem : g.left x ∈ closure ({y} : Set Y.scheme) :=
        specializes_iff_mem_closure.1 hs
      rwa [hcl.closure_eq] at hmem
    exact hg ⟨y, hgy⟩
  haveI : CompactSpace Y.scheme :=
    QuasiCompact.compactSpace_of_compactSpace Y.structureMap
  let ι0 : {x : Y.scheme // Order.height x = 1} := ⟨y, hy1⟩
  have hsingle : ∀ y' : Y.scheme,
      ((Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence Y.scheme).symm
        (Finsupp.single ι0 1)).1 y' =
        if y' = y then 1 else 0 := by
    intro y'
    simp only [Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence, LinearEquiv.symm_symm]
    erw [LinearEquiv.ofBijective_apply, Finsupp.lsum_single]
    change (Function.locallyFinsuppWithin.single y (1 : ℤ)) y' = _
    rw [Function.locallyFinsuppWithin.single_apply]
  have himg : imageCycle g.left =
      (g.left.residueDegree η : ℤ) •
        (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence Y.scheme).symm
          (Finsupp.single ι0 1) := by
    apply Subtype.ext
    ext y'
    have h2 := hsingle y'
    rw [hcoef]
    change _ = (g.left.residueDegree η : ℤ) *
      ((Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence Y.scheme).symm
        (Finsupp.single ι0 1)).1 y'
    rw [h2]
    by_cases h : y' = y <;> simp [h, hy1]
  have hrespos : 0 < g.left.residueDegree η := by
    letI : Algebra (Y.over.left.residueField y) (C.left.residueField η) :=
      (g.left.residueFieldMap η).hom.toAlgebra
    haveI : IsScalarTower ℂ (Y.over.left.residueField y) (C.left.residueField η) :=
      IsScalarTower.of_algebraMap_eq fun c => (g.left.residueFieldMap_algebraMap ℂ η c).symm
    haveI : LocallyOfFiniteType (Y.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    haveI : LocallyOfFiniteType C.hom :=
      inferInstanceAs (LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)))
    haveI : Algebra.EssFiniteType ℂ (C.left.residueField η) := by
      rw [Scheme.residueFieldBaseAlgebra_eq_compHom]
      exact Stacks.AlgebraicGeometry.residueField_essFiniteType ℂ C.hom η
    have htrη : Algebra.trdeg ℂ (C.left.residueField η) = 1 := by
      have h := TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField ℂ η
      rw [hηheight] at h
      have hfin : Algebra.trdeg ℂ (C.left.residueField η) < Cardinal.aleph0 :=
        TauCeti.AlgebraicGeometry.trdeg_residueField_lt_aleph0 ℂ η
      have hto : (Algebra.trdeg ℂ (C.left.residueField η)).toNat = 1 := by
        exact_mod_cast h.symm
      rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin, hto]
      simp
    have htrY : Algebra.trdeg ℂ (Y.over.left.residueField y) = 1 := by
      have h := TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField
        (X := Y.over.left) ℂ y
      rw [hy1] at h
      have hfin : Algebra.trdeg ℂ (Y.over.left.residueField y) < Cardinal.aleph0 :=
        TauCeti.AlgebraicGeometry.trdeg_residueField_lt_aleph0 (X := Y.over.left) ℂ y
      have hto : (Algebra.trdeg ℂ (Y.over.left.residueField y)).toNat = 1 := by
        exact_mod_cast h.symm
      rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin, hto]
      simp
    have hadd := trdeg_add_eq ℂ (Y.over.left.residueField y) (A := C.left.residueField η)
    have ht0 : Algebra.trdeg (Y.over.left.residueField y) (C.left.residueField η) = 0 := by
      have hadd' : Algebra.trdeg (Y.over.left.residueField y) (C.left.residueField η) +
          Algebra.trdeg ℂ (Y.over.left.residueField y) =
          0 + Algebra.trdeg ℂ (Y.over.left.residueField y) := by
        rw [add_comm, hadd, htrη, htrY, zero_add]
      have hfinY : Algebra.trdeg ℂ (Y.over.left.residueField y) < Cardinal.aleph0 := by
        rw [htrY]; exact Cardinal.one_lt_aleph0
      exact (Cardinal.add_right_inj_of_lt_aleph0 hfinY).mp hadd'
    haveI : Algebra.IsAlgebraic (Y.over.left.residueField y) (C.left.residueField η) :=
      trdeg_eq_zero_iff.mp ht0
    haveI : Algebra.EssFiniteType (Y.over.left.residueField y) (C.left.residueField η) :=
      Algebra.EssFiniteType.of_comp ℂ (Y.over.left.residueField y) (C.left.residueField η)
    haveI : Module.Finite (Y.over.left.residueField y) (C.left.residueField η) :=
      Algebra.finite_of_essFiniteType_of_isAlgebraic
    exact Module.finrank_pos
  obtain ⟨D, hDO, hDC, i, hic, hif, hig⟩ :=
    cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative
      Y.structureMap y hy1
  letI : D.Over (Spec (.of ℂ)) := hDO
  haveI : D.IsCurveOver ℂ := hDC
  haveI : IsClosedImmersion i := hic
  have hpair : cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        Y.structureMap A
        ((Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence Y.scheme).symm
          (Finsupp.single ι0 1)) =
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj A).eulerDegree ℂ :=
    oneCyclePairing_single_eq_eulerDegree Y.structureMap A y hy1 D i hif hig
  have hDpos : 0 < ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj A).eulerDegree ℂ :=
    eulerDegree_pos_of_isAmple_restrict_integralProjectiveCurve Y D i hic hif A hA
  have heq : cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        Y.structureMap A (imageCycle g.left) =
      (g.left.residueDegree η : ℤ) *
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj A).eulerDegree ℂ := by
    rw [himg, map_zsmul, hpair, smul_eq_mul]
  rw [heq]
  exact mul_pos (by exact_mod_cast hrespos) hDpos

end HodgeAtoms
