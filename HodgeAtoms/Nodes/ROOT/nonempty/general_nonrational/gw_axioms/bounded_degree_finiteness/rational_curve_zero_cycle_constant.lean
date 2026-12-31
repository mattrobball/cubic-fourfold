module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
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
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

@[blueprint "rational_curve_zero_cycle_constant"]
theorem rationalCurveZeroCycleConstant
    (Y : SmoothProjectiveComplexVariety) (C : Over (Spec (.of ℂ)))
    (hC : letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩; C.left.IsCurveOver ℂ)
    [AlgebraicGeometry.IsNoetherian C.left] (g : C ⟶ Y.over)
    (hg : imageCycle g.left = 0) :
    ∃ y : ComplexPoint Y.over,
      Point.continuousMap g = ContinuousMap.const _ y := by
  classical
  haveI : IsAlgClosed ℂ := Complex.isAlgClosed
  letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
  haveI : C.left.IsCurveOver ℂ := hC
  set η : C.left := genericPoint C.left with hηdef
  set y : Y.over.left := g.left η with hydef
  have hηheight : Order.height η = 1 := by
    have hgen : IsGenericPoint η ⊤ := genericPoint_closure _
    have h1 := hgen.height_eq_topologicalKrullDim
    rw [(inferInstance : C.left.IsCurveOver ℂ).topologicalKrullDim_eq_one] at h1
    exact_mod_cast h1
  have hηcomp : closure {η} ∈ irreducibleComponents C.left := by
    rw [genericPoint_closure]
    refine ⟨?_, ?_⟩
    · exact IrreducibleSpace.isIrreducible_univ _
    · intro s _ _
      exact Set.subset_univ s
  have hrespos : Order.height y = 1 → g.left.residueDegree η ≠ 0 := by
    intro hy1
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
      have h := TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField ℂ y
      rw [hy1] at h
      have hfin : Algebra.trdeg ℂ (Y.over.left.residueField y) < Cardinal.aleph0 :=
        TauCeti.AlgebraicGeometry.trdeg_residueField_lt_aleph0 ℂ y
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
    have hpos : 0 < g.left.residueDegree η := Module.finrank_pos
    exact hpos.ne'
  have hy_ne_one : Order.height y ≠ 1 := by
    intro hy1
    have hcoeff : (imageCycle g.left).1 y = 0 := by
      rw [hg]
      rfl
    rw [imageCycle_apply] at hcoeff
    have hcompfin : {x : C.left | closure {x} ∈ irreducibleComponents C.left}.Finite :=
      Set.Finite.preimage (fun x _ y _ hxy => (inseparable_iff_closure_eq.mpr hxy).eq)
        TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    have hSfin : {x : C.left | g.left x = y ∧ closure {x} ∈ irreducibleComponents C.left ∧
        Order.height x = 1 ∧ Order.height (g.left x) = 1}.Finite :=
      hcompfin.subset fun x hx => hx.2.1
    rw [finsum_mem_eq_finite_toFinset_sum _ hSfin] at hcoeff
    have hηS : η ∈ hSfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨hydef.symm, hηcomp, hηheight, hy1⟩
    have hterm : (g.left.residueDegree η : ℤ) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (s := hSfin.toFinset)
        (f := fun x : C.left => (g.left.residueDegree x : ℤ))
        (fun x _ => Int.natCast_nonneg _)).mp hcoeff η hηS
      exact h
    exact hrespos hy1 (by exact_mod_cast hterm)
  have hy0 : Order.height y = 0 := by
    have hle : Order.height y ≤ 1 := by
      have h := TauCeti.AlgebraicGeometry.height_apply_le_of_locallyOfFiniteType_source
        ℂ g.left η
      rwa [hηheight] at h
    generalize Order.height y = a at hle hy_ne_one ⊢
    induction a using ENat.recTopCoe with
    | top => simp at hle
    | coe n =>
      have hn : n ≤ 1 := by exact_mod_cast hle
      have hn1 : n ≠ 1 := by exact_mod_cast hy_ne_one
      have hn0 : n = 0 := by omega
      simp [hn0]
  have hyclosed : IsClosed ({y} : Set Y.over.left) := by
    have hcl : closure {y} ⊆ {y} := by
      intro z hz
      by_contra hne
      have hzy : z ≠ y := by simpa using hne
      have hspec : y ⤳ z := specializes_iff_mem_closure.mpr hz
      have hnot : ¬ y ≤ z := by
        intro hle
        exact hzy (Specializes.antisymm hle hspec).eq
      have hlt : z < y := ⟨hspec, hnot⟩
      have hfin : Order.height z < ⊤ := by
        have hle := Order.height_mono hlt.le
        rw [hy0] at hle
        exact lt_of_le_of_lt hle (by simp)
      have hlt' := Order.height_strictMono hlt hfin
      rw [hy0] at hlt'
      simp at hlt'
    have hceq : closure {y} = {y} := Set.Subset.antisymm hcl subset_closure
    rw [← hceq]
    exact isClosed_closure
  have hconst_underlying : ∀ z : Point ℂ C, (Point.map g z).underlying = y := by
    intro z
    rw [Point.underlying_map]
    have hspec : η ⤳ z.underlying := genericPoint_specializes _
    have hspec' : y ⤳ g.left z.underlying := hspec.map g.left.continuous
    have hmem : g.left z.underlying ∈ closure {y} := specializes_iff_mem_closure.mp hspec'
    rw [hyclosed.closure_eq] at hmem
    exact hmem
  have hy0point : ∃ y0 : ComplexPoint Y.over, y0.underlying = y := by
    refine ⟨Over.homMk (pointOfClosedPoint Y.over.hom y hyclosed)
      (by simpa using pointOfClosedPoint_comp Y.over.hom y hyclosed), ?_⟩
    show (SpecToEquivOfLocalRing Y.over.left (.of ℂ)
      (pointOfClosedPoint Y.over.hom y hyclosed)).1 = y
    rw [SpecToEquivOfLocalRing_apply_fst]
    exact pointOfClosedPoint_apply Y.over.hom y hyclosed _
  have huniq : ∀ z₁ z₂ : ComplexPoint Y.over,
      z₁.underlying = z₂.underlying → z₁ = z₂ := by
    intro z₁ z₂ h
    ext
    refine AlgebraicGeometry.ext_of_apply_closedPoint_eq Y.over.hom ?_ ?_ ?_
    · simpa using z₁.w
    · simpa using z₂.w
    · have e1 : z₁.underlying = z₁.left (IsLocalRing.closedPoint ℂ) := rfl
      have e2 : z₂.underlying = z₂.left (IsLocalRing.closedPoint ℂ) := rfl
      rw [← e1, ← e2]
      exact h
  obtain ⟨y0, hy0u⟩ := hy0point
  refine ⟨y0, ?_⟩
  apply ContinuousMap.ext
  intro z
  show Point.map g z = y0
  exact huniq (Point.map g z) y0 (by rw [hconst_underlying z, hy0u])

end HodgeAtoms
